# A225551 | A formally checked diameter for king and queen against king

**For every n ≥ 9 the maximum of the minimum forced mating times is
2n − 3 − ⌊n/2⌋ White moves.** In fact every legal starting position in this formulation
is won within that time. For n=8 the answer is 10, not 9.

- [Problem and conventions](https://lefttosolve.com/p/oeis-a225551), [OEIS](https://oeis.org/A225551).
  Coordinates start at zero. White is to move; the initial Black king is not in check.
  Stalemate is not a win. Capturing the queen is a draw.
- [Main proof](src/A225551.lean) · [Type and dependency checks](src/NXCheck.lean) · [Proof guide](Guide.md).
- [Independent definitions](src/OriginalSpec.lean) · [Transport](src/StatementAudit.lean).
  `OMA.S_oeis_a225551.main` has the problem's exact type. `OMA.solution` is also
  checked against `type_of% @OMA.S_oeis_a225551.main`. This is a standalone
  local proof, not a submission to or acceptance by any platform.
- `reference/oeis-a225551.txt` is the **original open problem**, including its unfinished
  ending. No file under `reference` is compiled or imported. The solver is entirely
  in `src/*.lean`. The two reference logs are examples, not trusted results.

## Replay from source

Use Python 3.11+, Lean **4.33.1**, and the Mathlib revision in `lake-manifest.json`.
The archive contains no compiled project objects. Unpack it before running.
Keep line endings unchanged. No model, GPU, chess database or workbench is needed.

With an existing project that has **the same Lake lock and built packages**:

```powershell
# Example on the workstation. Run from the unpacked A225551 directory.
py -3.13 -X utf8 -I -B verify.py --formal 'C:\path\to\pinned-lean-project'
```

On a different machine with Python, Git and Elan, obtain the dependencies in the unpacked
directory first. The dependency download needs network access. Use the pinned
manifest, **not** an update to a newer Mathlib. For example:

```sh
lake exe cache get
python3 -I -B verify.py
```

An installed Lean can be selected explicitly using `--lean PATH`. To keep logs at a chosen
location, supply a **new** directory with `--build PATH`. The default is a unique
temporary directory; each invocation is a completely new build, one module at a time.
Allow tens of minutes and ample RAM for the finite-board kernel checks, depending on the
hardware. `--check-files` checks bytes and statement alignment only, not the proof.
`--fresh` additionally asks Lean's bundled `leanchecker` to replay the constants reachable
from `NXCheck` into an empty environment; it is **the same kernel**, not a second prover.

`verify.py` checks the archive manifest and reference, resets `LEAN_PATH` to the empty
build directory and compiled packages, checks each direct import path, builds in
[dependency order](order.json), and checks the exact examples and axiom reports.
The final `verified.json` is written **only on success**. The trusted base includes the
installed toolchain and libraries; the archive checksum is not a signature.
For a manual audit, the command per module from `src` is
`lean -j 3 -o <build>/<module>.olean <module>.lean` with the same path.
The crucial outputs are `NXCheck.log` and `StatementAudit.log`. The only permitted
axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Credits and scope

The problem is credited to Sudharsan Rajendiran. The formal problem text and rules
are adapted from [Left to Solve](https://github.com/lefttosolve2/open-math-agents),
`statements/oeis-a225551.lean`, Git blob `0261204e2c7c79b5498388e843556237a9b7320d`.
See [NOTICE](third_party/open-math-agents/NOTICE) and [LICENSE](third_party/open-math-agents/LICENSE)
for the upstream material. `SolRules` narrows imports; `WValue` retains the supremum.
The six foundation modules reuse local KQK-A225551 work. The proof and the checks
were assembled in MathWorkbench. This release contains
neither the exploratory assistants' transcripts nor the numerical search tools;
none of those are assumptions of the proof.

The new proof and verification code in this release are licensed under
[Apache License 2.0](LICENSE). Upstream notices are retained in [NOTICE](NOTICE)
and [the bundled upstream notices](third_party/open-math-agents/NOTICE).

### Contribution record

- Project and research direction: Dexiu Zhang.
- Main proof and Lean formalization: GPT-6.3 Astra (Persistent Mode).
- Ideas and research methods: Zero (Dots), GPT-6.3 Astra (exploratory work), and Dexiu Zhang.
- Earlier exploration and verification: Zero (Dots), GPT-6.2 Astra, GPT-6.2 Sol, Neon, and Dexiu Zhang.

## 中文速读

本包是本机证明的源码版。先看 [总装定理](src/A225551.lean) 中的 `allStarts`（对所有合法初局）、
`sharp`（明确给出最慢初局）和 `greatest`（最大值真的取到）。`on75` 还证明具体一盘的最短杀恰为 110 白着。
复核时在解压后的目录执行上面的 PowerShell 命令。看 `verified.json`，不要把原题文本中的占位当成证明，
也不要把仅核对哈希的输出当成重新运行了 Lean。原项目不必改动。
