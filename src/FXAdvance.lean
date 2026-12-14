import FXJoin
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest

set_option maxHeartbeats 700000

theorem relay {m : Pack} (ok : Grid m) {k : ℕ}
    (pos : 1 ≤ k) {h : ℤ} {X w q u p : Pt}
    (high : 4 ≤ h) (old : Ridge.Active (m (stage (k+1))) h X w q) (act : Act w q u p) :
    Escape (Ridge.Active (m (stage k))) (h+1) (plus X (sub u w)) u p := by
  obtain ⟨P,mem,hp,reach⟩ := Beam.beam_rep act.2.2.2.2.1
  rcases lookup ok mem hp act.2.2.2.1 act.2.2.2.2.2.1 with ⟨adj,f⟩|⟨even,odd,two,_,_⟩
  · exact ⟨p,adj,f,.inl rfl⟩
  rcases old with ⟨rfl,_⟩|⟨_,e,small,cell⟩
  · omega
  have hy := step_size (cell_box cell) act
  have req := Ridge.request hp reach cell act
  have pay : lit (enlarge (offer (m (stage k) false) false (snap 5 u) P))
      (plus (sub X e) (sub u w)) := by
    by_cases last : k = 1
    · subst k;exact hit_cover two req
    by_cases exit : k = 2
    · subst k;exact (hit_and.mp (hit_cover odd req)).2
    by_cases bit : k%2 = 0
    · rw [show stage k = .even by simp [stage,last,exit,bit]]
      rw [show stage (k+1) = .odd by unfold stage;split_ifs <;> first | rfl | omega] at req
      exact (hit_and.mp (hit_cover odd req)).1
    · rw [show stage k = .odd by simp [stage,last,exit,bit]]
      rw [show stage (k+1) = .even by unfold stage;split_ifs <;> first | rfl | omega] at req
      exact hit_cover even req
  obtain ⟨d,hd,ans⟩ := hit_grow hy pay
  apply Ridge.grantHigh (offer_sound (m:=m (stage k)) (low:=false) hp hy hd
    (by decide) ans) (by omega)
  simp [Box] at small ⊢;omega

theorem promote {m : Pack} (ok : Grid m) {X w q u p : Pt}
    (old : Cell (m .odd) true X w q) (act : Act w q u p) :
    Escape (Ridge.Active (m .even)) 4 (plus X (sub u w)) u p := by
  obtain ⟨P,mem,hp,reach⟩ := Beam.beam_rep act.2.2.2.2.1
  rcases lookup ok mem hp act.2.2.2.1 act.2.2.2.2.2.1 with ⟨adj,f⟩|⟨_,_,_,low,_⟩
  · exact ⟨p,adj,f,.inl rfl⟩
  have ans := hit_cover low (Ridge.request hp reach old act)
  apply Ridge.grantHigh (offer_zero (m:=m .even) (low:=false) hp (step_size (cell_box old) act) ans)
    (by decide)
  simp [Box]

#print axioms relay
#print axioms promote
end KQKLab.Crest
