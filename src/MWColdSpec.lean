import KWindows

/-! Local two-seat windows. Neither sum bound is a heuristic. The deleted
    corner cells prevent a known costly entry when an extreme coordinate is met. -/
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Seats sm)
namespace KQKLab.Cold
def Up (q p : Pt) : Prop :=
  -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -2 ≤ p.2 ∧ p.2 ≤ 2 ∧ 0 ≤ sm p ∧ sm p ≤ 2 ∧
  (p = (1,-1) → q.2 ≠ 0)
def Down (q p : Pt) : Prop :=
  -2 ≤ p.1 ∧ p.1 ≤ 1 ∧ -2 ≤ p.2 ∧ p.2 ≤ 1 ∧ -1 ≤ sm p ∧ sm p ≤ 1 ∧
  (p = (1,-2) → q.2 ≠ -1) ∧ (p = (-2,1) → q.1 ≠ -1)
end KQKLab.Cold
