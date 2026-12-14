import MWFoldNear

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
namespace KQKLab.Tile
set_option maxHeartbeats 1400000

local macro "remoteQ" : tactic =>
  `(tactic| (refine ⟨.inr ⟨?_,?_⟩,?_,?_,?_⟩
             · unfold Box; omega
             · simp [Box]
             · intro b hb
               simp [DefenseLine,Box] at hb ⊢
               omega
             · simp <;> omega
             · simp <;> omega))

theorem queen_rep {p : Pt} (e : p ≠ O) : ∃ P ∈ queens, LikeQ p P := by
  by_cases near : Box 4 p
  · exact ⟨p,queen_near e near,.inl rfl,fun _ _ => Iff.rfl,Iff.rfl,Iff.rfl⟩
  unfold Box at near
  by_cases h0 : -1 ≤ p.1 ∧ p.1 ≤ 1
  · refine ⟨(p.1,5),?_,?_⟩
    · simp [queens]; omega
    · remoteQ
  by_cases h1 : -1 ≤ p.2 ∧ p.2 ≤ 1
  · refine ⟨(5,p.2),?_,?_⟩
    · simp [queens]; omega
    · remoteQ
  by_cases h2 : -2 ≤ p.1+p.2 ∧ p.1+p.2 ≤ 2
  · refine ⟨(5,p.1+p.2-5),?_,?_⟩
    · simp [queens]; omega
    · remoteQ
  by_cases h3 : -2 ≤ p.1-p.2 ∧ p.1-p.2 ≤ 2
  · refine ⟨(5,5-(p.1-p.2)),?_,?_⟩
    · simp [queens]; omega
    · remoteQ
  exact ⟨(5,2),by decide,by remoteQ⟩

#print axioms dir_mem
#print axioms source_mem
#print axioms king_rep
#print axioms queen_rep
end KQKLab.Tile

