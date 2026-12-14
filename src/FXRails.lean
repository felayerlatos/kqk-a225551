import FXData
import PXRemote
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest

set_option maxHeartbeats 7000000
set_option maxRecDepth 4096

private def rails (j : Stage) :=
  (region 4).all fun w => ((0,4) :: sources).all (edgeTest (sheets j false) j w)
private theorem r0 : rails .even = true := by decide +kernel
private theorem r1 : rails .odd = true := by decide +kernel
private theorem r2 : rails .two = true := by decide +kernel
private theorem r3 : rails .one = true := by decide +kernel

theorem bounds : Fence sheets := by
  intro j w bw q mem
  have ok : rails j = true := by
    cases j
    · exact r0
    · exact r1
    · exact r2
    · exact r3
  exact List.all_eq_true.mp (List.all_eq_true.mp ok w (region_ok.mpr bw)) q mem

#print axioms bounds
end KQKLab.Crest
