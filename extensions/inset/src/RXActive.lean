import RXMask

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Ridge
set_option maxHeartbeats 900000
theorem slidesFrom {m : Deck} {low : Bool} {X w q p P : Pt} 
    (reach : ∀ q : Pt, Box 3 q → DefenseLine q p → Beam.reaches q P = true)
    (clear : ¬DefenseLine q O) (mv : DefenseLine q p) (old : Cell m low X w q) :
    lit (slide (m low) low (snap 5 w) P) X := by
  have a := hit_and.mp old.2
  refine hit_and.mpr ⟨hit_or.mpr ?_,a.2⟩
  have i := snap_label w
  by_cases smallQ : Box 3 q
  · right
    refine hit_total.mpr ⟨q,source_mem smallQ clear,?_⟩
    rw [if_pos (reach q smallQ mv),i]
    exact a.1
  · left
    have j : code q=49 := by simp [code,away smallQ]
    rw [i,← j]
    exact a.1

theorem request {m : Deck} {low : Bool} {X w q u p P : Pt} (hp : LikeQ p P)
    (reach : ∀ q : Pt, Box 3 q → DefenseLine q p → Beam.reaches q P = true)
    (old : Cell m low X w q) (act : Act w q u p) :
    lit (requireCell m low (snap 5 u) P) (plus X (sub u w)) := by
  obtain ⟨_,clear,ne,_,_,_,mv⟩ := act
  apply hit_or.mpr
  rcases mv with ⟨a,e⟩|⟨e,s⟩
  · subst p; right; exact walk_hit hp clear ne a old
  · subst u; left
    have same : plus X (sub w w)=X := by simp [plus]
    rw [same]
    exact slidesFrom reach clear s old


theorem grantHigh {m : Deck} {h r : ℤ} {T Y u p : Pt}
    (a : Award m false r Y u p) (height : 4 ≤ h) (shift : Box (h-4-r) (sub T Y)) :
    Escape (Active m) h T u p := by
  obtain ⟨d,adj,far,take|⟨safe,e,small,base⟩⟩ := a
  · exact ⟨d,adj,far,.inl take⟩
  refine ⟨d,adj,far,.inr ⟨safe,.inr ⟨height,plus (sub T Y) e,?_,?_⟩⟩⟩
  · simp [Box] at small shift ⊢; omega
  · have eq : sub (plus T d) (plus (sub T Y) e) = sub (plus Y d) e := by
      simp [Prod.ext_iff,sub];omega
    rw [eq];exact base

theorem grantLow {m : Deck} {Y u p : Pt} (a : Award m true 0 Y u p) :
    Escape (Active m) (2+1) Y u p := by
  obtain ⟨d,adj,far,take|⟨safe,e,small,base⟩⟩ := a
  · exact ⟨d,adj,far,.inl take⟩
  have eq : sub (plus Y d) e = plus Y d := by
    simp [Box,Prod.ext_iff,sub,plus] at small ⊢;omega
  rw [eq] at base
  exact ⟨d,adj,far,.inr ⟨safe,.inl ⟨by decide,base⟩⟩⟩

private theorem advance {m : Deck} (ok : Grid m) {h : ℤ} {X w q u p : Pt}
    (old : Active m h X w q) (act : Act w q u p) :
    Escape (Active m) (h+1) (plus X (sub u w)) u p := by
  have far := act.2.2.2.1
  have np := act.2.2.2.2.1
  have ne := act.2.2.2.2.2.1
  obtain ⟨P,mem,hp,reach⟩ := Beam.beam_rep np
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
  simp only [certRow,ns,Bool.false_or,eat,Bool.false_eq_true,if_false,Bool.and_eq_true] at row
  rcases old with ⟨rfl,cell⟩|⟨height,e,small,cell⟩
  · have ans := hit_cover row.1.1 (request hp reach cell act)
    apply grantHigh (offer_zero (m:=m) (low:=false) hp (step_size (cell_box cell) act) ans)
      (by decide)
    simp [Box]
  · have hy := step_size (cell_box cell) act
    obtain ⟨d,hd,ans⟩ := hit_grow hy (hit_cover row.1.2 (request hp reach cell act))
    apply grantHigh (offer_sound (m:=m) (low:=false) hp hy hd (by decide) ans) (by omega)
    simp [Box] at small ⊢; omega


theorem activeClosed {m : Deck} (ok : Grid m) : Closed (Active m) := by
  refine ⟨?_,fun _ _ _ _ _ _ old act => advance ok old act⟩
  intro h X w q old
  rcases old with ⟨rfl,cell⟩|⟨_,e,small,cell⟩
  · exact cell.1
  · have bd := cell_box cell
    simp [Box] at bd small ⊢; omega

#print axioms activeClosed
end KQKLab.Ridge
