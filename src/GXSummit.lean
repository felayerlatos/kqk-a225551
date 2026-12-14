import GXRun
import FXGrid
import FXRails

/-! The conjectured lower bound, not the upper bound. Every statement
is about the unmodified predicates and function of the question. -/
open OMA.S_oeis_a225551
open KQKLab.Crest
namespace KQKLab.Result

theorem summitGame {n s : ℕ} (big : 8 ≤ s ∧ 2*s ≤ n ∧ n ≤ 2*s+1) :
    Start n (0,0) (0,2*(s:ℤ)-1) ((s:ℤ)+1,(s:ℤ)+1) ∧
    (∃ k, Win n k (0,0) (0,2*(s:ℤ)-1) ((s:ℤ)+1,(s:ℤ)+1)) ∧
    ¬Win n (2*n-4-s) (0,0) (0,2*(s:ℤ)-1) ((s:ℤ)+1,(s:ℤ)+1) := by
  obtain ⟨legal,won⟩ := Board.launchWin (by omega) big.2
  exact ⟨legal,won,slow checked bounds big⟩

theorem summit75 : Start 75 (0,0) (0,73) (38,38) ∧
    (∃ k, Win 75 k (0,0) (0,73) (38,38)) ∧ ¬Win 75 109 (0,0) (0,73) (38,38) :=
  summitGame (s:=37) (by decide)


#print axioms summitGame
#print axioms summit75
end KQKLab.Result
