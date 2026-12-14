import PXHotAsk

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local KQKLab.Tile
namespace KQKLab.Launch
set_option maxHeartbeats 700000

private theorem liftHigh {m : Deck} {h r : ℤ} {T Y u p : Pt}
    (a : Award m false r Y u p) (height : 4 ≤ h) (shift : Box (h-4-r) (sub T Y)) :
    Escape (Live m) h T u p := by
  obtain ⟨d,adj,far,take|⟨safe,e,small,base⟩⟩ := a
  · exact ⟨d,adj,far,.inl take⟩
  refine ⟨d,adj,far,.inr ⟨safe,.inr (.inr ⟨height,plus (sub T Y) e,?_,?_⟩)⟩⟩
  · simp [Box] at small shift ⊢; omega
  · have eq : sub (plus T d) (plus (sub T Y) e) = sub (plus Y d) e := by
      simp [Prod.ext_iff,sub];omega
    rw [eq];exact base

private theorem liftLow {m : Deck} {Y u p : Pt} (a : Award m true 0 Y u p) :
    Escape (Live m) (2+1) Y u p := by
  obtain ⟨d,adj,far,take|⟨safe,e,small,base⟩⟩ := a
  · exact ⟨d,adj,far,.inl take⟩
  have eq : sub (plus Y d) e = plus Y d := by
    simp [Box,Prod.ext_iff,sub,plus] at small ⊢;omega
  rw [eq] at base
  exact ⟨d,adj,far,.inr ⟨safe,.inr (.inl ⟨by decide,base⟩)⟩⟩

private theorem advance {m : Deck} (ok : Stable m) {h : ℤ} {X w q u p : Pt}
    (old : Live m h X w q) (act : Act w q u p) :
    Escape (Live m) (h+1) (plus X (sub u w)) u p := by
  have far := act.2.2.2.1
  have np := act.2.2.2.2.1
  have ne := act.2.2.2.2.2.1
  obtain ⟨P,mem,hp⟩ := queen_rep np
  have a := snap_match u
  have ns : skip (snap 5 u) P = false := by
    by_contra bad
    have eq : Box 4 (snap 5 u) ∧ snap 5 u=P := by simpa [skip] using bad
    exact ne ((same_near a eq.1).trans (eq.2.trans (same_near hp.1 (eq.2 ▸ eq.1)).symm))
  by_cases eat : capture (snap 5 u) P = true
  · have good : KAdj O P ∧ Far (snap 5 u) P := by simpa [capture] using eat
    have hd := adj_box good.1
    have same := same_near hp.1 (by unfold Box at hd ⊢;omega)
    exact ⟨P,good.1,match_far a hd good.2,.inl same.symm⟩
  have far' : Far (snap 5 u) O := by
    have symm : Match4 (snap 5 u) u := by
      rcases a with eq|⟨b,c⟩
      · exact .inl eq.symm
      · exact .inr ⟨c,b⟩
    exact match_far symm (by simp [Box]) far
  have row := ok _ (snap_box u) far' P mem
  simp only [testRow,ns,Bool.false_or,eat,Bool.false_eq_true,if_false,Bool.and_eq_true] at row
  rcases old with ⟨rfl,seed⟩|⟨rfl,cell⟩|⟨height,e,small,cell⟩
  · have b : Box 4 X := by rw [seed.1];simp [Box]
    apply liftLow
    exact offer_zero hp (step_size b act) (hit_cover row.2 (spark_hit a hp seed act))
  · have ans := hit_cover row.1.1 (asked hp cell act)
    apply liftHigh (offer_zero (m:=m) (low:=false) hp (step_size (cell_box cell) act) ans)
      (by decide)
    simp [Box]
  · have hy := step_size (cell_box cell) act
    obtain ⟨d,hd,ans⟩ := hit_grow hy (hit_cover row.1.2 (asked hp cell act))
    apply liftHigh (offer_sound (m:=m) (low:=false) hp hy hd (by decide) ans) (by omega)
    simp [Box] at small ⊢; omega

theorem hot {m : Deck} (ok : Stable m) (go : Entry (Live m)) : Ready (Live m) := by
  refine ⟨?_,go,fun _ _ _ _ _ _ old act => advance ok old act⟩
  intro h X w q old
  rcases old with ⟨rfl,seed⟩|⟨rfl,cell⟩|⟨_,e,small,cell⟩
  · rw [seed.1]; simp [Box]
  · exact cell.1
  · have bd := cell_box cell
    simp [Box] at bd small ⊢; omega

#print axioms hot
end KQKLab.Launch
