import MWRows

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
namespace KQKLab.Tile
set_option maxHeartbeats 1400000

theorem dir_mem {a : Pt} (e : KAdj O a) : a ∈ dirs := by
  simp [KAdj,O,abs_le,Prod.ext_iff] at e
  simp [dirs,Prod.ext_iff]; omega

theorem source_mem {q : Pt} (e : Box 3 q) (f : ¬DefenseLine q O) : q ∈ sources := by
  simp [Box,DefenseLine] at e f
  obtain ⟨x,y⟩ := q
  dsimp at e f
  have r : x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  rcases r with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [sources] <;> omega

private theorem row {x : ℤ} (e : -4 ≤ x ∧ x ≤ 4) :
    x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨
    x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega

theorem king_rep {u : Pt} (e : Far u O) : ∃ U ∈ kings, Match4 u U := by
  by_cases near : Box 4 u
  · refine ⟨u,?_,.inl rfl⟩
    obtain ⟨x,y⟩ := u
    simp [Box,Far] at e near
    rcases row (x := x) (by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [kings] <;> omega
  · exact ⟨(5,0),by decide,.inr ⟨near,by simp [Box]⟩⟩

theorem queen_near {p : Pt} (e : p ≠ O) (near : Box 4 p) : p ∈ queens := by
  obtain ⟨x,y⟩ := p
  simp [O,Prod.ext_iff] at e
  simp [Box] at near
  rcases row (x := x) (by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [queens] <;> omega


end KQKLab.Tile
