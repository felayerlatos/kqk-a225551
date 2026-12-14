import OriginalSpec
import A225551

/-! Type transport with two disjoint sets of rules. OriginalSpec uses
the full upstream Mathlib environment and does not import the proof. -/
namespace OriginalSpec

theorem sameRules : OnBoard = OMA.S_oeis_a225551.OnBoard ∧ KAdj = OMA.S_oeis_a225551.KAdj ∧
    dirs = OMA.S_oeis_a225551.dirs ∧ Slide = OMA.S_oeis_a225551.Slide ∧
    Reach = OMA.S_oeis_a225551.Reach ∧ Attacked = OMA.S_oeis_a225551.Attacked ∧
    BMove = OMA.S_oeis_a225551.BMove ∧ WMove = OMA.S_oeis_a225551.WMove ∧
    Start = OMA.S_oeis_a225551.Start :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem sameWin : Win = OMA.S_oeis_a225551.Win := by
  funext n k
  induction k with
  | zero =>
    funext w q b
    rw [Win,OMA.S_oeis_a225551.Win]
  | succ k ih =>
    funext w q b
    rw [Win,OMA.S_oeis_a225551.Win,ih]
    rfl

theorem sameValue : a = OMA.S_oeis_a225551.a := by
  funext n
  unfold a OMA.S_oeis_a225551.a
  rw [sameWin]
  rfl

theorem main : ∀ n : ℕ, 8 < n → (a n : ℤ) = 2 * n - 3 - ((n / 2 : ℕ) : ℤ) := by
  rw [sameValue]
  exact OMA.S_oeis_a225551.main
end OriginalSpec

theorem OMA.solution : type_of% @OMA.S_oeis_a225551.main := by
  rw [← OriginalSpec.sameValue]
  exact OriginalSpec.main

example : ∀ n : ℕ, 8 < n → (OriginalSpec.a n : ℤ) = 2 * n - 3 - ((n / 2 : ℕ) : ℤ) :=
  OriginalSpec.main
example : ∀ n : ℕ, 8 < n → (OMA.S_oeis_a225551.a n : ℤ) = 2*n-3-((n/2:ℕ):ℤ) :=
  OMA.solution

#check OriginalSpec.sameRules
#print axioms OriginalSpec.sameRules
#check OriginalSpec.sameWin
#print axioms OriginalSpec.sameWin
#check OriginalSpec.sameValue
#print axioms OriginalSpec.sameValue
#check OriginalSpec.main
#print axioms OriginalSpec.main
#check OMA.solution
#print axioms OMA.solution
