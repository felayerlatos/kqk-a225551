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

theorem summit {n : ℕ} (hn : 16 ≤ n) : 2*n-3-n/2 ≤ a n := by
  obtain ⟨legal,won,slow⟩ := summitGame (s:=n/2) (n:=n) (by omega)
  have := from_game legal won slow
  omega

theorem conjecturedLower (n : ℕ) (hn : 16 ≤ n) :
    2*(n:ℤ)-3-((n/2:ℕ):ℤ) ≤ (a n:ℤ) := by
  have := summit hn
  omega

theorem summit75 : Start 75 (0,0) (0,73) (38,38) ∧
    (∃ k, Win 75 k (0,0) (0,73) (38,38)) ∧ ¬Win 75 109 (0,0) (0,73) (38,38) :=
  summitGame (s:=37) (by decide)

theorem lower110 : 110 ≤ a 75 := summit (n:=75) (by decide)

#print axioms summitGame
#print axioms summit
#print axioms conjecturedLower
#print axioms summit75
#print axioms lower110
end KQKLab.Result
