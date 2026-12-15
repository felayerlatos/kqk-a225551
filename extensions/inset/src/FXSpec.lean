import PXMask
import MWPlay
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest

inductive Stage where
  | even | odd | two | one
  deriving DecidableEq, Repr

def stage (k : ℕ) : Stage :=
  if k = 1 then .one else if k = 2 then .two else
    if k % 2 = 0 then .even else .odd

abbrev mirror (w : Pt) : Pt := (-w.1,w.2)

/-- Number of layers that must be left free on the positive file.
A positive queen offset on the actual wall is geometrically impossible. -/
def toll (j : Stage) (w q : Pt) : ℤ :=
  if small 3 q && decide (0 < q.1) then 0 else
  match j with
  | .even => if w.1 ≤ -4 then 2 else 0
  | .odd => if w.1 ≤ -4 then 2 else if w.1 = -3 then 1 else 0
  | .two =>
    if w.2 < -3 ∨ 3 < w.2 then 0 else
    if w.1 = -2 then 1 else
    if w.1 = -3 then
      if small 3 q && decide (
          (q.1 = -3 ∧ -1 ≤ w.2 ∧ w.2 ≤ 1 ∧ (q.2 = 2 ∨ q.2 = -2)) ∨
          (q.1 = -2 ∧ (q.2 = 1 ∨ q.2 = -1))) then 0 else 2
    else 0
  | .one =>
    if w.1 = -2 ∧ -2 ≤ w.2 ∧ w.2 ≤ 2 then
      if small 3 q && decide (q.1 = -3 ∧
          ((w.2 < 0 ∧ q.2 = 1) ∨ (0 < w.2 ∧ q.2 = -1))) then 0 else 2
    else 0

def Guard (j : Stage) (h : ℤ) (X w q : Pt) : Prop :=
  Box h X ∧ X.1 + toll j w q ≤ h ∧ -X.1 + toll j (mirror w) (mirror q) ≤ h ∧
    X.2 + toll j w.swap q.swap ≤ h ∧ -X.2 + toll j (mirror w.swap) (mirror q.swap) ≤ h

end KQKLab.Crest
