import JXPulse
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem auditC : bank [11,12,13,14,15,16] = true := by decide +kernel
#print axioms auditC
end KQKLab.Push
