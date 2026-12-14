import GXSummit
import HXFinite

/-! Both sides are closed on the small boards. The unbounded lower estimate
is complete. The equivalence at the end precisely identifies the remaining
obligation, using winnability (not all starts) in the quantifier. -/
open OMA.S_oeis_a225551
open OMA.S_oeis_a225551.OddWitness
open private least39 isLeast39 depths39 boundDepth39 from WValue
namespace KQKLab.Result

abbrev target (n : ℕ) := 2*n-3-n/2
def Bound (n k : ℕ) : Prop :=
  ∀ w q b, Start n w q b → (∃ j, Win n j w q b) → Win n k w q b

theorem hard {n : ℕ} (lo : 9 ≤ n) :
    ∃ w q b, Start n w q b ∧ (∃ j, Win n j w q b) ∧ ¬Win n (2*n-4-n/2) w q b := by
  by_cases few : n≤15
  · have legal := Matrix.original lo
    obtain ⟨_,all,prev⟩ := Matrix.solved lo (by omega)
    exact ⟨_,_,_,legal,⟨_,all _ _ _ legal⟩,prev⟩
  obtain ⟨legal,won,prev⟩ := summitGame (n:=n) (s:=n/2) (by omega)
  exact ⟨_,_,_,legal,won,prev⟩

theorem lowerNat {n : ℕ} (lo : 9 ≤ n) : 2*n-3-n/2 ≤ a n := by
  obtain ⟨_,_,_,legal,won,prev⟩ := hard lo
  have := from_game legal won prev
  omega

theorem lower : ∀ n : ℕ, 8 < n → (a n : ℤ) ≥ 2 * n - 3 - ((n / 2 : ℕ) : ℤ) := by
  intro n hn
  have := lowerNat hn
  omega

theorem small : ∀ n : ℕ, 8 < n → n ≤ 17 →
    (a n : ℤ) = 2 * n - 3 - ((n / 2 : ℕ) : ℤ) := by
  intro n lo hi
  have := (Matrix.solved lo hi).1
  omega

theorem upper_iff {n k : ℕ} (lo : 9 ≤ n) : a n ≤ k ↔ Bound n k := by
  constructor
  · intro bound w q b st won
    have least := isLeast39 won
    have mem : least39 n w q b ∈ depths39 n := ⟨w,q,b,st,least⟩
    have val : least39 n w q b ≤ a n := le_csSup (boundDepth39 n) mem
    exact KnightRun.liftBudget (show Win n (least39 n w q b) w q b from least.1) (by omega)
  intro bound
  obtain ⟨w,q,b,st,won,_⟩ := hard lo
  have inhabited : (depths39 n).Nonempty := ⟨_,w,q,b,st,isLeast39 won⟩
  apply csSup_le inhabited
  rintro i ⟨W,Q,B,s,least⟩
  exact least.2 (bound _ _ _ s ⟨i,least.1⟩)

theorem remaining :
    (∀ n : ℕ, 8 < n → (a n : ℤ) = 2 * n - 3 - ((n / 2 : ℕ) : ℤ)) ↔
      ∀ n : ℕ, 18 ≤ n → Bound n (2*n-3-n/2) := by
  constructor
  · intro h n hi
    apply (upper_iff (by omega)).mp
    have := h n (by omega);omega
  intro h n lo
  by_cases hi : n ≤ 17
  · exact small n lo hi
  have top := (upper_iff lo).mpr (h n (by omega))
  have bot := lower n lo
  omega

#print axioms hard
#print axioms lower
#print axioms small
#print axioms remaining
end KQKLab.Result
