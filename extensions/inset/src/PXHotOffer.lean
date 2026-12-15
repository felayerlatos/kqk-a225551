import PXMask

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local KQKLab.Tile
namespace KQKLab.Launch
set_option maxHeartbeats 700000

theorem snap_match (u : Pt) : Match4 u (snap 5 u) := by
  simp [Match4,Box,Prod.ext_iff,snap,trim]; omega

theorem snap_box (u : Pt) : Box 5 (snap 5 u) := by
  simp [Box,snap,trim]

private theorem trim_step {x d : ℤ} (hd : -1 ≤ d ∧ d ≤ 1) :
    trim 4 (trim 5 x - d) = trim 4 (x-d) := by
  unfold trim; omega

theorem snap_step (u : Pt) {d : Pt} (hd : Box 1 d) :
    label (sub (snap 5 u) d) = label (sub u d) := by
  simp only [label,snap,trim_step (x:=u.1) (d:=d.1) ⟨hd.1,hd.2.1⟩,
    trim_step (x:=u.2) (d:=d.2) hd.2.2]

theorem snap_label (u : Pt) : label (snap 5 u) = label u := by
  simpa [sub] using snap_step u (d:=O) (by simp [Box])

private theorem in_window {X : Pt} {low : Bool} (h : Box 7 X)
    (m : lit (window low) X) : Box (radius low) X := by
  cases low
  · exact in_rect h m
  · change lit square3 X at m
    simp only [lit,square3,shortRow,Nat.testBit_or,Nat.testBit_shiftLeft,
      Nat.testBit_two_pow_sub_one,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,slot] at m
    change Box 3 X
    unfold Box at h ⊢
    omega

theorem offer_sound {m : Deck} {low : Bool} {Y u p P e : Pt} {r : ℤ}
    (q : LikeQ p P) (hy : Box 5 Y) (he : Box r e) (hr : r ≤ 1)
    (ans : lit (offer (m low) low (snap 5 u) P) (sub Y e)) : Award m low r Y u p := by
  obtain ⟨d,mem,used⟩ := hit_total.mp ans
  have adj := from_dirs mem
  have hd := adj_box adj
  by_cases choose : (wide (snap 5 u) d && !ray P d) = true
  · have ok : Far (snap 5 u) d ∧ ¬DefenseLine P d := by
      simpa only [Bool.and_eq_true, wide_ok, Bool.not_eq_true',← Bool.not_eq_true,ray_ok] using choose
    have offP : ¬DefenseLine p d := fun e' => ok.2 ((q.2.1 d hd).mp e')
    refine ⟨d,adj,match_far (snap_match u) hd ok.1,.inr ⟨offP,e,he,?_⟩⟩
    rw [if_pos choose] at used
    have b : Box 6 (sub Y e) := by simp [Box] at hy he ⊢;omega
    have c : Box 1 (opp d) := by simp [Box] at hd ⊢;omega
    have v := (hit_push b c).mp used
    have eq : sub (sub Y e) (opp d) = sub (plus Y d) e := by
      simp [Prod.ext_iff,opp];omega
    rw [eq] at v
    have near : Box 7 (sub (plus Y d) e) := by simp [Box] at hy hd he ⊢;omega
    refine ⟨in_window near (hit_and.mp v).2,?_⟩
    unfold piece at v ⊢
    rw [snap_step u hd] at v
    rw [match_step q.1 hd]
    exact v
  · rw [if_neg choose] at used
    exact (hit_zero used).elim

theorem offer_zero {m : Deck} {low : Bool} {Y u p P : Pt} (q : LikeQ p P)
    (hy : Box 5 Y) (ans : lit (offer (m low) low (snap 5 u) P) Y) : Award m low 0 Y u p := by
  apply offer_sound (e:=O) q hy (by simp [Box]) (by decide)
  simpa [sub] using ans

#print axioms snap_match
#print axioms offer_zero
end KQKLab.Launch
