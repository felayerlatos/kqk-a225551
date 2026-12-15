# A225551 refinement: restricting the White king

On an n × n board, let d be a nonnegative integer with 2d < n. Consider all legal White-to-move king-and-queen versus king starts in which the **starting** White king is at least d squares from every edge. For n ≥ 9, the largest minimum forced mating time in that set is exactly **2n − 3 − ⌊n/2⌋ − d White moves**.

This restricts the set of initial positions, not the king's subsequent moves. It is a maximum over the inset square, not a statement about every individual square or every position on a ring. In zero-based coordinates, a witness can always be chosen with White's king at (d,d), a corner of the inset square. At d=0 the result recovers [A225551](https://oeis.org/A225551). It also implies that every globally extremal start has White's king on the outer rim.

For n=75 and d=37 the only allowed White king square is the center. With White king (37,37), queen (34,34) and Black king (39,38), mate takes exactly **73 White moves**, versus a worst case of **110** on the unrestricted board.

## Where to read the proof

- [OXInset](src/OXInset.lean) establishes the upper bound for the restricted start. [OXSmall](src/OXSmall.lean) and the linked layer modules cover the finite cases.
- [OXCenter](src/OXCenter.lean) and [OXReturn](src/OXReturn.lean) are part of the general lower-bound argument.
- [OXDepth](src/OXDepth.lean) assembles both bounds: see `profile`, `atCorner`, `greatestDepth`, `savesExactly`, `extremalEdge` and `middle75`. [OXGap](src/OXGap.lean) demonstrates why an inset maximum should not be read as a common value for every square on the same ring.
- [OXCheck](src/OXCheck.lean) checks the exact statements. [Recorded Lean output](reference/OXCheck.log) from the original workbench run lists only `propext`, `Classical.choice` and `Quot.sound` for the named results.

## Replay

This is an isolated source bundle taken from the Plus edition, with the base modules pinned locally so it does not mix build products with the compact edition at the repository root. Use Python 3.11+ and Lean 4.33.1. From this directory, use the pinned Mathlib dependency cache, as described in the [main verification instructions](../../README.md#replay-from-source). For a new dependency directory, run `lake exe cache get` here first; the supplied `lake-manifest.json` fixes the revisions.

```sh
python3 -I -B verify.py --only depth
```

On Windows, substitute `py -3.13` for `python3`. If the matching Mathlib environment is already installed elsewhere, pass `--formal PATH` rather than preparing it again. This target builds 163 source modules in a fresh output directory and checks OXCheck. The saved receipt is from the original Lean run, not a claim that publication itself triggered another clean rebuild. No precompiled objects or private workbench files are included.

The original proof release and OEIS entry are separate from this refinement. Attribution and licensing follow the [repository notes](../../README.md#credits-and-scope) and the included notices.
