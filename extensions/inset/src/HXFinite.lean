import HXSlice
import HX15
import HX16
import HX17
open OMA.S_oeis_a225551
open KCentral (Pt Far)
namespace KQKLab.Matrix

set_option maxHeartbeats 3000000
theorem batch {n : ℕ} (a : 9 ≤ n) (b : n ≤ 17) : test n (2*n-4-n/2) = true := by
  rcases (show n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 ∨ n=16 ∨ n=17 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finite9
  · exact finite10
  · exact finite11
  · exact finite12
  · exact finite13
  · exact finite14
  · exact finite15
  · exact finite16
  · exact finite17

theorem solved {n : ℕ} (lo : 9 ≤ n) (hi : n ≤ 17) :
    a n = 2*n-3-n/2 ∧ (∀ W Q B, Start n W Q B → Win n (2*n-3-n/2) W Q B) ∧
       ¬Win n (2*n-4-n/2) (0,0) (1,0) (middle n) := by
  have res := finite lo hi (batch lo hi)
  rw [show 2*n-4-n/2+1=2*n-3-n/2 by omega] at res
  exact res

/-- The high-board witness cannot be used to close the smallest board. -/
theorem switchNine : Win 9 10 (0,0) (0,7) (5,5) ∧ ¬Win 9 9 (0,0) (0,7) (5,5) ∧
    ¬Win 9 10 (0,0) (1,0) (5,5) := by
  have on : Inside 9 (0,0) (0,7) (5,5) := by simp [Inside,OnBoard]
  have d : cell 9 (won 9 10) (0,0) (0,7) (5,5) := by
    exact ⟨by decide,by decide +kernel⟩
  have early : (won 9 9).testBit (pos 9 (0,0) (0,7) (5,5)).toNat = false :=
    by decide +kernel
  obtain ⟨st,h⟩ := (exactly (by decide) 10 on).mp d
  refine ⟨h,?_,(solved (n:=9) (by decide) (by decide)).2.2⟩
  intro fast
  have t := ((exactly (by decide) 9 on).mpr ⟨st,fast⟩).2
  rw [early] at t;contradiction

#print axioms solved
#print axioms switchNine
end KQKLab.Matrix
