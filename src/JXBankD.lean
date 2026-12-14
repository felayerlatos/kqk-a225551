import JXPulse
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem auditD : bank [17,18,19,20,21] = true := by decide +kernel
#print axioms auditD
end KQKLab.Push
