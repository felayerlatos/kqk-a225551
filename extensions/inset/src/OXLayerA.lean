import OXLayers
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Matrix
namespace KQKLab.Inner

set_option maxHeartbeats 12000000
set_option maxRecDepth 12288

theorem proof9 : layers 9 = true := by decide +kernel
theorem proof10 : layers 10 = true := by decide +kernel
theorem proof11 : layers 11 = true := by decide +kernel
theorem proof12 : layers 12 = true := by decide +kernel
theorem proof13 : layers 13 = true := by decide +kernel
theorem proof14 : layers 14 = true := by decide +kernel
#print axioms proof14
end KQKLab.Inner
