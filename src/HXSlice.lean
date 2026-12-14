import HXValue
open OMA.S_oeis_a225551
open KCentral (Pt Far)
namespace KQKLab.Matrix

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/-- Just below the domain of the conjecture. The 8x8 maximum is 10, not 9.
The slowest start used here is different from the middle family. -/
theorem boundary : a 8 = 10 := by
  have st : Start 8 (0,0) (1,1) (5,4) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,Shared.centre_not_attacked ?_⟩ <;>
      simp [OnBoard,KAdj,abs_le,Prod.ext_iff,Shared.DefenseLine]
  exact (exactFrom (k:=9) (by decide) (by decide +kernel) st (by decide +kernel)).1

theorem finite9 : test 9 10 = true := by decide +kernel
theorem finite10 : test 10 11 = true := by decide +kernel
theorem finite11 : test 11 13 = true := by decide +kernel
theorem finite12 : test 12 14 = true := by decide +kernel
theorem finite13 : test 13 16 = true := by decide +kernel
theorem finite14 : test 14 17 = true := by decide +kernel

#print axioms boundary
#print axioms finite14
end KQKLab.Matrix
