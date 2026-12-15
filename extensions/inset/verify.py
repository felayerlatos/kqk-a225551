"""Rebuild the KQK proof from text only (Python 3.11+, Lean 4.33.1 and Mathlib).
No calls to a generator, solver, network service or the original workbench.
"""
from __future__ import annotations
import argparse, hashlib, json, os, re, shutil, subprocess, sys, tempfile, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
UPSTREAM = 'd4b11760f5ed128cb622fa4058ea014c19261d4d97c74fb7850b8ddd3361db01'
MATHLIB = '0df444a360eaa60ab8c11dca51a86af692955474'
ALLOWED = {'propext','Classical.choice','Quot.sound'}
EXACT = 'OMA.S_oeis_a225551.main'
BIND = 'OMA.solution'
ROOK_RULES = 'e8b42fdcb78929bf9b4f3a34be6d6de17cfb649938504ca81d1e8f7f010525e9'

def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def require(cond, reason):
    if not cond:
        raise ValueError(reason)

def read(path):
    return json.loads(path.read_bytes())

def inspect():
    for entry in (HERE/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        want, name=entry.split('  ',1)
        require(digest(HERE/name)==want,'Changed file: '+name)
    ref=HERE/'reference'/'oeis-a225551.txt'   # data only, never imported
    require(digest(ref)==UPSTREAM,'Unrecognized problem source')
    contents=ref.read_bytes()
    block=contents[contents.index(b'/-- The square'):contents.index(b'theorem main')].strip()
    original=(HERE/'src/OriginalSpec.lean').read_bytes()
    require(original[original.index(b'/-- The square'):original.index(b'end OriginalSpec')].strip()==block,
            'The independent rules do not match the archived problem')
    claim=contents.split(b'theorem main',1)[1].split(b':= by',1)[0]
    require(b'theorem main'+claim+b':= by' in (HERE/'src/A225551.lean').read_bytes(),
            'The proved statement does not match the problem text')
    plan=read(HERE/'order.json')
    names=plan['modules']
    require(names[147:150]==['NXCheck','OriginalSpec','StatementAudit'], 'Wrong principal checks')
    require(set(plan['audit'])<=set(names),'Missing supplemental checks')
    extras=read(HERE/'reference/extra.json') if (HERE/'reference/extra.json').exists() else {}
    for entry in extras.values():
        modules=entry['modules']
        require(list(entry['theorems'])==plan['audit'][entry['entry']] and
                entry['entry']==modules[-1] and set(modules)<=set(names) and
                len(set(modules))==len(modules),'Supplement mismatch')
    if 'rook25' in extras:
        record=read(HERE/'reference/rook-rules.json')
        text=(HERE/'src/RQRules.lean').read_text(encoding='utf8')
        rules=text[text.index('namespace OMA.S_oeis_a225552'):text.index('end OMA.S_oeis_a225552')]
        rules=''.join(re.sub(r'/-.*?-/','',rules,flags=re.S).split())
        require(record['sha256']==ROOK_RULES==hashlib.sha256(rules.encode('utf8')).hexdigest()
                and record['chars']==len(rules)==944,'Different rook definitions')
        require('KQKLab.Rook.rook25' in plan['audit']['RQCheck'],'Missing single rook case')
    plan['extras']=extras
    require(len(names)==len(set(names)) and set(names)=={p.stem for p in (HERE/'src').glob('*.lean')},
            'Unexpected or missing Lean source')
    for m in names:
        require(re.fullmatch('[A-Za-z][A-Za-z0-9_]*',m),m)
        text=(HERE/'src'/(m+'.lean')).read_text(encoding='utf8')
        require(not re.search(r'\b(sorry|admit|axiom|native_decide|run_cmd|unsafe)\b',text),
                'Refused proof syntax in '+m)
    require(EXACT in plan['audit']['NXCheck'] and BIND in plan['audit']['StatementAudit'],'Missing audit')
    print('Text verified: '+str(len(names))+' modules, original rules and exact statement.',flush=True)
    return plan

def check_axioms(log, names):
    found={}
    for name in names:
        q=re.escape(name)
        require(re.search(r'(?m)^'+q+r'(\s|:)',log),'Missing type: '+name)
        match=re.search("(?m)^'"+q+r"' depends on axioms:\s*\[([^\]]*)\]",log)
        if match:
            items={a.strip() for a in match[1].split(',') if a.strip()}
        else:
            require(re.search("(?m)^'"+q+"' does not depend on any axioms",log),'Missing axioms: '+name)
            items=set()
        require(items<=ALLOWED,'Unexpected axioms: '+str(items-ALLOWED))
        found[name]=sorted(items)
    return found

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--formal',type=Path,default=HERE,
        help='read-only dependency project holding lake-manifest.json and .lake/packages')
    parser.add_argument('--lean',type=Path,help='path to the Lean 4.33.1 executable')
    parser.add_argument('--build',type=Path,help='a NEW directory to create for outputs (default: unique temporary directory)')
    parser.add_argument('--threads',type=int,default=3,help='Lean concurrency per module; board reductions capped at 3')
    parser.add_argument('--check-files',action='store_true',help='hash, statement and syntax checks only, no proof replay')
    parser.add_argument('--fresh',action='store_true',help='also replay NXCheck and imports via leanchecker --fresh')
    parser.add_argument('--only',help='replay just one optional result and its imports, e.g. rook25')
    args=parser.parse_args()
    plan=inspect()
    if args.only:
        if args.fresh or args.only not in plan['extras']:
            parser.error('--only needs an included supplemental target and no --fresh')
        selected=plan['extras'][args.only]
        plan['modules']=selected['modules']
        plan['audit']={selected['entry']:list(selected['theorems'])}
        print('Isolated target:',args.only,'with',len(plan['modules']),'modules.',flush=True)
    if args.check_files:
        print('No Lean proof checked in this mode.')
        return
    require(1<=args.threads<=32,'Invalid thread count')
    formal=args.formal.resolve()
    packages=formal/'.lake/packages'
    manifest=read(formal/'lake-manifest.json')
    expected=read(HERE/'lake-manifest.json')
    pins=lambda mf:{item['name']:item['rev'] for item in mf['packages']}
    require(pins(manifest)==pins(expected) and pins(manifest)['mathlib']==MATHLIB,'Wrong package lock')
    paths=[packages/p/'.lake/build/lib/lean' for p in sorted(pins(expected))]
    paths=[p.resolve() for p in paths if p.is_dir()]
    require(any((p/'Mathlib.olean').is_file() for p in paths),'Build the pinned Mathlib first; see README')
    bundled=formal/'.runtime/lean-4.33.1-windows/bin/lean.exe'
    lean=str(args.lean.resolve()) if args.lean else (str(bundled) if bundled.is_file() else shutil.which('lean'))
    require(lean,'Lean not found')
    if args.build:
        build=args.build.resolve()
        build.mkdir(parents=True,exist_ok=False)
    else:
        build=Path(tempfile.mkdtemp(prefix='kqk-lean-')).resolve()
    print('Empty build directory: '+str(build),flush=True)
    src=HERE/'src'
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[build,*paths])),LEAN_NUM_THREADS=str(args.threads))
    def ask(*cmd, data=None):
        return subprocess.check_output([lean,*cmd],input=data,env=env,cwd=src,encoding='utf8').strip()
    version=ask('--version')
    require('version 4.33.1,' in version,version)
    lib=(Path(ask('--print-prefix'))/'lib/lean').resolve()
    print(version,flush=True)
    report=dict(compiler=version,mathlib=MATHLIB,scope=args.only or 'full',modules=[],theorems={})
    start=time.monotonic()
    built=set()
    for i,name in enumerate(plan['modules'],1):
        source=src/(name+'.lean')
        before=digest(source)
        log=build/(name+'.log')
        resolved=ask('--deps','--stdin',data=source.read_text(encoding='utf8')).splitlines()
        require(resolved,'No imports for '+name)
        for dep in resolved:
            p=Path(dep).resolve()
            require(p in built or p.is_relative_to(lib) or any(p.is_relative_to(b) for b in paths),
                    'Unexpected import: '+str(p))
        target=build/(name+'.olean')
        t=time.monotonic()
        jobs=min(3,args.threads) if name.startswith(('HX','OXLayer','OXSmall','ZX','RQ')) else args.threads
        with log.open('xb') as stream:
            rc=subprocess.run([lean,'-j',str(jobs),'-o',str(target),source.name],
                env=dict(env,LEAN_NUM_THREADS=str(jobs)),cwd=src,stdout=stream,stderr=subprocess.STDOUT).returncode
        seconds=round(time.monotonic()-t,3)
        body=log.read_text(encoding='utf8',errors='replace')
        require(rc==0 and target.exists() and digest(source)==before,'Failed: '+str(log)+'\n'+body[-1200:])
        require(not re.search(r'error:|sorryAx|uses .sorry.|Lean\.ofReduceBool|native_decide',body),
                'Rejected output: '+str(log))
        if name in plan['audit']:
            report['theorems'].update(check_axioms(body,plan['audit'][name]))
        built.add(target)
        report['modules'].append(dict(name=name,threads=jobs,seconds=seconds,source=before,log=digest(log),code=rc))
        print(f'[{i}/{len(plan["modules"])}] {name}  {seconds}s',flush=True)
    if args.fresh:
        tool=lib.parent.parent/'bin'/('leanchecker.exe' if os.name=='nt' else 'leanchecker')
        checked=subprocess.check_output([str(tool),'-v','--fresh','NXCheck'],cwd=build,
            env=dict(env,LEAN_NUM_THREADS='1'),encoding='utf8')
        require('replaying NXCheck with --fresh' in checked,'Unexpected leanchecker output')
        report['leanchecker']=checked.strip()
    inspect()
    report['seconds']=round(time.monotonic()-start,3)
    result=build/'verified.json'
    result.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
    if args.only:
        print('OK:',args.only,selected['entry'])
    else:
        print('OK:',EXACT,report['theorems'][EXACT],'\nOK:',BIND,report['theorems'][BIND])
    print(len(report['modules']),'modules,',len(report['theorems']),'signatures and axiom reports checked.')
    print('Saved:',result)

if __name__=='__main__':
    main()
