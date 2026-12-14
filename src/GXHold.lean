import GXSpec

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far depth placed nextStart)
open KQKLab.Local KQKLab.Tile KQKLab.Play
namespace KQKLab.Crest
set_option maxHeartbeats 700000

private theorem passes {w q b Q : Pt} (mv : Reach (fun r => r=w ∨ r=b) q Q) :
    Pass (sub w b) (sub q b) (sub Q b) := by
  intro bad
  simp only at bad
  obtain ⟨d,mem,k,pos,eq,free⟩ := mv
  simp only [OMA.S_oeis_a225551.dirs,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Prod.ext_iff] at eq
  · apply free (w.1-q.1).toNat (by omega) (by omega)
    left; simp [Prod.ext_iff];omega
  all_goals omega

theorem action {n : ℕ} {w q b W Q : Pt} (st : Start n w q b) (clear : ¬DefenseLine q b)
    (mv : WMove n w q b W Q) :
    Act (sub w b) (sub q b) (sub W b) (sub Q b) ∧ Pass (sub w b) (sub q b) (sub Q b) := by
  obtain ⟨_,_,ne,nb,wide⟩ := placed st mv
  constructor
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · have p := KCentral.farStart st; simp [Far] at p ⊢;omega
    · simp [DefenseLine] at clear ⊢;omega
    · have p := st.2.2.2.1; simp [Prod.ext_iff,sub] at p ⊢;omega
    · simp [Far] at wide ⊢;omega
    · simp [Prod.ext_iff,O,sub] at nb ⊢;omega
    · simp [Prod.ext_iff,sub] at ne ⊢;omega
    · rcases mv with km|qm
      · refine .inl ⟨?_,by rw [km.1]⟩
        have p := km.2.2.1; simp [KAdj,abs_le,sub,Prod.ext_iff] at p ⊢;omega
      · refine .inr ⟨by rw [qm.1],?_⟩
        have p := queenLine qm.2.2.2.2; simp [DefenseLine] at p ⊢;omega
  · rcases mv with km|qm
    · rw [km.1]; unfold Pass;omega
    · exact passes qm.2.2.2.2

private theorem interiorStep {n k : ℕ} {w q b : Pt} (st : Start n w q b)
    (d : depth n (k+1) b) : ¬Win n (k+1) w q b := by
  induction k generalizing w q b with
  | zero =>
    rintro ⟨W,Q,m,live,all⟩
    obtain ⟨_,on,_,ne,far⟩ := placed st m
    have none : ¬∃ u, BMove n W Q b u := fun ⟨u,a⟩ => (all u a).2
    exact none (KCentral.interior on ne far d (live.resolve_right none))
  | succ k ih =>
    rintro ⟨W,Q,m,live,all⟩
    obtain ⟨_,on,_,ne,far⟩ := placed st m
    have near : depth n 1 b := by unfold depth at d ⊢;omega
    have replies := live.elim (KCentral.interior on ne far near) id
    obtain ⟨u,leg⟩ := replies
    obtain ⟨nc,good⟩ := all u leg
    apply ih (nextStart st m leg nc) _ good
    have step := leg.2.1
    simp only [KAdj,abs_le] at step
    unfold depth at d ⊢;omega

theorem guarded {M : Pack} {D : Policy} (ok : Grid M) (f : Fence M) (help : Support M D)
    (low : ∀ h X w q, D h X w q → h ≤ 8 ∧ Box 8 (sub X w))
    {n s k : ℕ} {w q b : Pt} {h : ℤ}
    (big : 8 ≤ s ∧ 2*s ≤ n ∧ n ≤ 2*s+1) (st : Start n w q b)
    (clock : h+k+2*(s:ℤ)+2=2*(n:ℤ)) (here : Play.At (Entry M D) s h w q b)
    (zone : Box 10 (sub (Play.sum s w b) (sub w b))) : ¬Win n k w q b := by
  induction k generalizing w q b h with
  | zero => exact id
  | succ k ih =>
    intro win
    have bd : depth n 2 b := by simp [Box,sum,depth] at zone ⊢;omega
    by_cases short : k+1 ≤ 2
    · exact interiorStep st (by unfold depth at bd ⊢;omega) win
    have inner : depth n 1 b := by unfold depth at bd ⊢;omega
    have phase : tint h = stage (k+1) := by
      unfold tint stage;split_ifs <;> first | rfl | omega
    have full := win
    obtain ⟨W,Q,mv,_,all⟩ := win
    obtain ⟨act,path⟩ := action st here.1 mv
    have eq : sum s W b = plus (sum s w b) (sub (sub W b) (sub w b)) := by
      simp [Prod.ext_iff,sum,plus];omega
    obtain ⟨clear,curr|detour⟩ := here
    · obtain ⟨height,live⟩ := curr
      by_cases high : 4 ≤ h
      · rw [phase] at live
        exact hold ok f big st high clock ⟨clear,live⟩ full
      have e : h=3 := by omega
      subst h
      rcases live with ⟨_,cell⟩|⟨high,_⟩
      · have promoted := promote ok cell act
        rw [←eq] at promoted
        obtain ⟨u,legal,res⟩ := transport inner promoted
        obtain ⟨nc,good⟩ := all u legal
        have even : stage k = .even := by unfold stage;split_ifs <;> first | rfl | omega
        apply hold ok f big (nextStart st mv legal nc) (h:=4) (by omega) (by omega) _ good
        rw [even]
        exact res.resolve_left nc
      · omega
    · have next := help.2 _ _ _ _ _ _ detour act path
      rw [←eq] at next
      obtain ⟨u,legal,res⟩ := transport inner next
      obtain ⟨nc,good⟩ := all u legal
      apply ih (nextStart st mv legal nc) (by omega) (res.resolve_left nc) _ good
      have small := (low _ _ _ _ detour).2
      have step := legal.2.1
      simp [Box,sum,KAdj,abs_le] at small step ⊢;omega

#print axioms guarded
end KQKLab.Crest
