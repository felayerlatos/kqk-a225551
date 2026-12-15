import LXEntry
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

/-! The only eleven-ply change-of-direction certificate. -/
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

theorem deep : ticket (-2,-1) (3,1) (-1) 11 all = true := by decide +kernel
#print axioms deep
end KQKLab.Push
