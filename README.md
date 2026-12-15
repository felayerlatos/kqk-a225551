# A225551 | A formally checked diameter for king and queen against king

**For every n ≥ 9 the maximum of the minimum forced mating times is
2n − 3 − ⌊n/2⌋ White moves.** In fact every legal starting position in this formulation
is won within that time. For n=8 the answer is 10, not 9.

- [Illustrated proof walkthrough](https://github.com/felayerlatos/zerogate/blob/main/showcase/workbench/A225551-reader.en.md) (English).
- [Stronger theorem: restricting the White king](extensions/inset/README.md). Starting at least d squares from every edge reduces the worst-case mate time by exactly d (n ≥ 9, 2d < n).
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
  in `src/*.lean`. The reference logs are examples, not trusted results.

## Compact edition (v1.1.0)

The Lean sources total **493,996 bytes across 144 modules**, including the independent statement audit. A clean rebuild with Lean 4.33.1 passed all 144 modules and all 15 signature and axiom checks. See the [rebuild receipt](reference/lite-verified.json), [exact theorem](reference/NXCheck.log), and [statement alignment](reference/StatementAudit.log). The statistics in [light.json](reference/light.json) describe the unpruned Lite precursor; [checks.json](reference/checks.json) refers to the original build.

Large certificate data is regenerated from the chess rules or shared using symmetry. The small custom term elaborators in [JXEdgeData](src/JXEdgeData.lean) and [FXData](src/FXData.lean) emit numeral trees; the Lean kernel checks the certificate obligations. Six unused modules were removed; helpers still needed by retained declarations are preserved. The source totals are for a multi-module package, not a Left to Solve submission. The [original v1.0.0](https://github.com/felayerlatos/kqk-a225551/releases/tag/v1.0.0) remains available.

## Replay from source

Use Python 3.11+, Lean **4.33.1**, and the Mathlib revision in `lake-manifest.json`.
The archive contains no compiled project objects. Unpack it before running.
Keep line endings unchanged. No model, GPU, chess database or workbench is needed.

With Python, Git and Elan, obtain the dependencies in the unpacked
directory first. The dependency download needs network access. Use the pinned
manifest, **not** an update to a newer Mathlib. For example:

```sh
lake exe cache get
python3 -I -B verify.py
```

An installed Lean can be selected explicitly using `--lean PATH`. To keep logs at a chosen
location, supply a **new** directory with `--build PATH`. The default is a unique
temporary directory; each invocation is a completely new build, one module at a time.
Use `--threads 6` for up to six Lean threads per module (finite-board checks
are capped at three to control peak memory). Allow tens of minutes and ample RAM for the finite-board kernel checks, depending on the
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

## AI use and contributions

GPT-6.3 Astra (Persistent Mode) produced the main mathematical proof and Lean formalization. Dexiu Zhang initiated and directed the project and does not claim mathematical credit for the proof. Zero (Dots), GPT-6.2 Astra, GPT-6.2 Sol, and Neon contributed to early exploration or verification. The proof has passed local Lean kernel checks and has not been accepted by Left to Solve.

## Credits and scope

The problem is credited to Sudharsan Rajendiran. The formal problem text and rules
are adapted from [Left to Solve](https://github.com/lefttosolve2/open-math-agents),
`statements/oeis-a225551.lean`, Git blob `0261204e2c7c79b5498388e843556237a9b7320d`.
See [NOTICE](third_party/open-math-agents/NOTICE) and [LICENSE](third_party/open-math-agents/LICENSE)
for the upstream material. `SolRules` narrows imports; `WValue` retains the supremum.
The six foundation modules reuse local KQK-A225551 work. The proof and the checks
were assembled in MathWorkbench. This directory is for local review. It contains
neither the exploratory assistants' transcripts nor the numerical search tools;
none of those are assumptions of the proof.

## 中文速读

本包是本机证明的源码版。先看 [总装定理](src/A225551.lean) 中的 `allStarts`（对所有合法初局）、
`sharp`（明确给出最慢初局）和 `greatest`（最大值真的取到）。`on75` 还证明具体一盘的最短杀恰为 110 白着。
复核时在解压后的目录按上面的步骤执行 `verify.py`。看 `verified.json`，不要把原题文本中的占位当成证明，
也不要把仅核对哈希的输出当成重新运行了 Lean。原项目不必改动。
