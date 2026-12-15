import LXTerminal
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem seats : (flags.all seatedCheck)=true := by decide +kernel
theorem loose : (flags.all fun e=>shortH.all (ordinary e))=true := by decide +kernel
theorem fixed : (flags.all fun e=>shortH.all (reserve e))=true := by decide +kernel
#print axioms seats
#print axioms loose
#print axioms fixed
end KQKLab.Push
