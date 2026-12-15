import HXMask
open OMA.S_oeis_a225551
open KCentral (Pt Far)
namespace KQKLab.Matrix

set_option maxHeartbeats 7000000
set_option maxRecDepth 8192
theorem finite17 : test 17 22 = true := by decide +kernel
#print axioms finite17
end KQKLab.Matrix
