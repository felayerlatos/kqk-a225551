import JXWall
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

set_option maxHeartbeats 1000000

theorem portal_fit {n : ℕ} {b : Pt} {t : Pt → ℕ} (hn : 18≤n) (ob : OnBoard n b) :
    Allowed n b (portal t (wall n b)) := by
  intro w q pd hit
  obtain ⟨p,r⟩ := pAnd.mp (pAnd.mp (pDiff.mp hit).1).1
  obtain ⟨ow,oq⟩ := (field_ok hn ob (post_trim _ _ pd p)).mp r
  exact ⟨p,ow,(fun _=>⟨oq.1,oq.2.1⟩),(fun _=>oq.2.2)⟩

theorem portal_live {n : ℕ} {b : Pt} (hn : 18≤n) (ob : OnBoard n b) :
    Active n b (liveAt (wall n b)) := by
  intro u p ou op ne sep bw hit
  have on : Pairs (sub u b) (crop (sub p b)) := ⟨five_six bw,crop_in _⟩
  rcases pOr.mp (pAnd.mp hit).2 with fast|walk
  · rcases pOr.mp fast with a|far
    · left
      apply (translated (b:=b)).mpr
      rw [sub_self];exact checked bw a
    by_cases h : offCorner (wall n b)=true
    · rw [if_pos h] at far
      have no := (pDiff.mp far).2
      rw [home_ok on] at no
      have long : 6 ≤ |p.1-b.1| ∨ 6 ≤ |p.2-b.2| := by
        by_contra bad
        have m : Box 5 (sub p b) := by
          have bad : |p.1-b.1|<6 ∧ |p.2-b.2|<6 := by omega
          simp only [Box,abs_lt] at bad ⊢;omega
        exact no (by rwa [shrink m])
      apply remote_live (by omega) ou op ob sep long
      rw [offCorner,decide_eq_true_eq] at h
      simp only [wall,ridge] at h
      unfold OnBoard at ob;omega
    · rw [if_neg h] at far;exact (bit_empty far).elim
  obtain ⟨d,dir,a⟩ := bit_gather.mp walk
  by_cases onb : nextTo (wall n b) d = true
  · rw [if_pos onb] at a
    obtain ⟨f,t⟩ := certain_ok a bw (dir_box dir)
    have v := (next_ok hn ob (dir_box dir)).mp onb
    have no : ¬Attacked u p (plus b d) := by
      rw [translated (b:=b),sub_plus];exact t
    right
    refine ⟨plus b d,v,go_delta dir,?_,?_,.inr no⟩ <;>
      simp only [Far,KAdj,abs_le,ne_eq,Prod.ext_iff] at f ⊢ <;> omega
  · rw [if_neg onb] at a;exact (bit_empty a).elim

theorem edge_sound {n : ℕ} (hn : 18≤n) (k : ℕ) {b : Pt} (ob : OnBoard n b) :
    Sound n k b (edgeLayer k (wall n b)) := by
  induction k generalizing b with
  | zero => exact sound_empty
  | succ k ih =>
    have goal : Sound n (k+1) b (previous (portal (edgeLayer k) (wall n b))) := by
      apply previous_sound (portal_fit hn ob)
      refine respond_finish ?_ ?_ (portal_live hn ob) ?_
      · intro v ov adj
        apply (next_ok hn ob (dir_box (deltas adj))).mpr
        rwa [plus_sub]
      · intro w q h;exact (pAnd.mp (pAnd.mp h).1).1
      · intro v ov adj w q box hit
        exact ih ov w q box (mix_ok hn ob ov adj hit)
    intro w q box hit
    exact goal w q box (pAnd.mp hit).2

#print axioms portal_live
#print axioms edge_sound
end KQKLab.Push
