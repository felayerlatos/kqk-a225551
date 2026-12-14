import HXMask
open OMA.S_oeis_a225551
open KCentral (Pt Far)
namespace KQKLab.Matrix

set_option maxHeartbeats 7000000
set_option maxRecDepth 8192
theorem finite16 : test 16 20 = true := by decide +kernel
#print axioms finite16
end KQKLab.Matrix
