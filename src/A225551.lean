import GXSummit
import HXFinite
import MXUpper

/-!
A225551. All lengths count White moves. Coordinates start at zero.
The large-board upper strategy does not presuppose a winnable position.
The explicit witnesses rule out every smaller clock, not just a given line.
-/
open OMA.S_oeis_a225551
open KCentral (Pt)
namespace KQKLab.Result

theorem allStarts (n : ℕ) (lo : 8<n) (w q b : Pt) (s : Start n w q b) :
    Win n (2*n-3-n/2) w q b := by
  by_cases small : n≤17
  · exact (Matrix.solved lo small).2.1 w q b s
  exact Push.force (by omega) w q b s

def rootQueen (n : ℕ) : Pt :=
  if n≤15 then (1,0) else (0,2*((n/2:ℕ):ℤ)-1)

theorem sharp (n : ℕ) (lo : 8<n) :
    Start n (0,0) (rootQueen n) (Matrix.middle n) ∧
    IsLeast {k | Win n k (0,0) (rootQueen n) (Matrix.middle n)} (2*n-3-n/2) := by
  have slow : Start n (0,0) (rootQueen n) (Matrix.middle n) ∧
      ¬Win n (2*n-4-n/2) (0,0) (rootQueen n) (Matrix.middle n) := by
    by_cases small : n≤15
    · rw [rootQueen,if_pos small]
      exact ⟨Matrix.original lo,(Matrix.solved lo (by omega)).2.2⟩
    rw [rootQueen,if_neg small]
    obtain ⟨s,_,t⟩ := summitGame (n:=n) (s:=n/2) (by omega)
    exact ⟨s,t⟩
  refine ⟨slow.1,allStarts n lo _ _ _ slow.1,?_⟩
  intro j win
  by_contra bad
  exact slow.2 (KnightRun.liftBudget
    (show Win n j (0,0) (rootQueen n) (Matrix.middle n) from win) (by omega))

theorem greatest (n : ℕ) (lo : 8<n) :
    IsGreatest {k | ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} k}
      (2*n-3-n/2) := by
  refine ⟨⟨_,_,_,sharp n lo⟩,?_⟩
  rintro i ⟨w,q,b,s,least⟩
  exact least.2 (allStarts n lo w q b s)

theorem diameter (n : ℕ) (lo : 8<n) : a n = 2*n-3-n/2 :=
  (greatest n lo).csSup_eq

theorem on75 : a 75 = 110 ∧
    IsLeast {k | Win 75 k (0,0) (0,73) (38,38)} 110 :=
  ⟨diameter 75 (by decide),(sharp 75 (by decide)).2⟩

end KQKLab.Result

namespace OMA.S_oeis_a225551

theorem main : ∀ n : ℕ, 8 < n → (a n : ℤ) = 2 * n - 3 - ((n / 2 : ℕ) : ℤ) := by
  intro n hn
  have v := KQKLab.Result.diameter n hn
  omega

end OMA.S_oeis_a225551

#print axioms OMA.S_oeis_a225551.main
