import LXTerminal
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem caught : (flags.all fun e=>shortH.all (unplanned e))=true := by decide +kernel
theorem expected : (flags.all fun e=>shortH.all (planned e))=true := by decide +kernel
#print axioms caught
#print axioms expected
end KQKLab.Push
