import OXLayers
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Matrix
namespace KQKLab.Inner

set_option maxHeartbeats 12000000
set_option maxRecDepth 12288

theorem proof17 : layers 17 = true := by decide +kernel
#print axioms proof17
end KQKLab.Inner
