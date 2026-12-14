import PXHotOffer
import MWAccess

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local KQKLab.Tile
namespace KQKLab.Launch
set_option maxHeartbeats 700000

theorem cell_box {m : Deck} {low : Bool} {X w q : Pt} (h : Cell m low X w q) : Box 4 X := by
  have bd := h.1
  cases low
  · exact bd
  · change Box 3 X at bd
    unfold Box at bd ⊢; omega

theorem slide_hit {m : Deck} {low : Bool} {X w q p P : Pt} (hp : LikeQ p P)
    (clear : ¬DefenseLine q O) (mv : DefenseLine q p) (old : Cell m low X w q) :
    lit (askSlide (m low) low (snap 5 w) P) X := by
  have a := hit_and.mp old.2
  refine hit_and.mpr ⟨hit_or.mpr ?_,a.2⟩
  have i := snap_label w
  by_cases smallQ : Box 3 q
  · right
    refine hit_total.mpr ⟨q,source_mem smallQ clear,?_⟩
    have cond : (!small 4 P || ray q P) = true := by
      by_cases close : Box 4 P
      · have e := same_near hp.1 close
        have d := ray_ok.mpr (e ▸ mv : DefenseLine q P)
        simp only [d,Bool.or_true]
      simp [away close]
    rw [if_pos cond,i]
    exact a.1
  · left
    have j : code q=49 := by simp [code,away smallQ]
    rw [i,← j]
    exact a.1

theorem walk_hit {m : Deck} {low : Bool} {X w q u P : Pt} (hp : LikeQ q P)
    (clear : ¬DefenseLine q O) (ne : w≠q)
    (adj : KAdj w u) (old : Cell m low X w q) :
    lit (askWalk (m low) low (snap 5 u) P) (plus X (sub u w)) := by
  let d := sub u w
  have step : KAdj O d := by simp [KAdj,abs_le,d,Prod.ext_iff] at adj ⊢;omega
  have defw : sub u d=w := by simp [d,sub]
  have hd := adj_box step
  have cond : ¬(small 4 (snap 5 u) && small 4 P && sub (snap 5 u) d == P) = true := by
    intro x
    simp only [Bool.and_eq_true, small_ok, beq_iff_eq] at x
    have atU := same_near (snap_match u) x.1.1
    have atP := same_near hp.1 x.1.2
    exact ne (by rw [← defw,atU,atP];exact x.2)
  have b : Box 6 (plus X d) := by
    have v := cell_box old;simp [Box] at hd v ⊢;omega
  have nd := off (match_off hp clear)
  simp only [askWalk,nd,Bool.false_eq_true,if_false]
  refine hit_total.mpr ⟨d,dir_mem step,?_⟩
  rw [if_neg cond]
  apply (hit_push b hd).mpr
  have e : sub (plus X d) d=X := by simp [sub]
  have i := snap_step u hd
  rw [defw] at i
  unfold piece
  rw [e,i,← match_code hp.1]
  exact old.2


theorem asked {m : Deck} {low : Bool} {X w q u p P : Pt} (hp : LikeQ p P)
    (old : Cell m low X w q) (act : Act w q u p) :
    lit (ask m low (snap 5 u) P) (plus X (sub u w)) := by
  obtain ⟨_,clear,ne,_,_,_,mv⟩ := act
  apply hit_or.mpr
  rcases mv with ⟨a,e⟩|⟨e,s⟩
  · subst p; right; exact walk_hit hp clear ne a old
  · subst u; left
    have same : plus X (sub w w)=X := by simp [plus]
    rw [same]
    exact slide_hit hp clear s old

theorem spark_hit {X w q u p U P : Pt} (hu : Match4 u U) (hp : LikeQ p P)
    (seed : Spark X w q) (act : Act w q u p) :
    lit (sparks U P) (plus X (sub u w)) := by
  obtain ⟨rfl,remote,state⟩ := seed
  obtain ⟨_,free,_,_,_,_,⟨a,rfl⟩|⟨rfl,line⟩⟩ := act
  · have big : ¬Box 4 P := fun b => remote ((same_near hp.1 b).symm ▸ b)
    have n := off (match_off hp free)
    have b : Box 4 u := by
      rcases state with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [KAdj,Box,abs_le] at a ⊢ <;> omega
    have eq := near_same hu b
    subst U
    have e : plus O (sub u w)=sub u w := by simp [plus]
    rw [e]; unfold sparks
    rcases state with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact hit_or.mpr (.inl (hit_or.mpr (.inr (bit_if (by simp [n,away big,a])))))
    · exact hit_or.mpr (.inr (bit_if (by simp [n,away big,a])))
  · have b : Box 4 u := by rcases state with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [Box]
    have eq := near_same hu b
    subst U
    have e : plus O (sub u u)=O := by simp [plus,O]
    rw [e]; unfold sparks
    apply hit_or.mpr; left; apply hit_or.mpr; left; apply hit_or.mpr
    rcases state with ⟨rfl,x⟩|⟨rfl,x⟩
    · have neq : P ≠ (2,0) := by
        intro h; subst P
        have f := same_near hp.1 (by simp [Box])
        exact x (f ▸ line)
      left; exact bit_if (by simp [neq])
    · have neq : P ≠ (0,2) := by
        intro h; subst P
        have f := same_near hp.1 (by simp [Box])
        exact x (f ▸ line)
      right; exact bit_if (by simp [neq])

end KQKLab.Launch
