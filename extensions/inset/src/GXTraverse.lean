import FXData
import GXSpine

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest
set_option maxHeartbeats 15000000

set_option maxRecDepth 4096
private theorem a0 : survey Crest.sheets 0 0 = true := by decide +kernel
private theorem a1 : survey Crest.sheets 0 1 = true := by decide +kernel
private theorem b0 : survey Crest.sheets 1 0 = true := by decide +kernel
private theorem b1 : survey Crest.sheets 1 1 = true := by decide +kernel
private theorem c0 : survey Crest.sheets 2 0 = true := by decide +kernel
private theorem c1 : survey Crest.sheets 2 1 = true := by decide +kernel

theorem surveyed : Surveyed Crest.sheets := by
  intro z h c l r
  rcases (show z=0 ∨ z=1 ∨ z=2 by omega) with rfl|rfl|rfl <;>
    rcases (show c=0 ∨ c=1 by omega) with rfl|rfl
  exact a0
  exact a1
  exact b0
  exact b1
  exact c0
  exact c1

#print axioms surveyed
end KQKLab.Crest


