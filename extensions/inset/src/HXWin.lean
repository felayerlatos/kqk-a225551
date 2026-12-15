import HXRules
open OMA.S_oeis_a225551
open KCentral (Pt Far)
namespace KQKLab.Matrix

set_option maxHeartbeats 1000000

/-- At a valid post-white triple the black side has at least one
legal alternative or is in check. Every legal reply must be paid, even
the capture square (on which a white legal start is impossible). -/
theorem finish_ok {n a : ℕ} {w q b : Pt} (small : n ≤ 17) (on : Inside n w q b) :
    cell n (finish n a) w q b ↔ Good w q b ∧
    (Attacked w q b ∨ ∃ v, BMove n w q b v) ∧
    ∀ v, BMove n w q b v → cell n a w q v := by
  have tight : Tight n (diff (reply n) a) :=
    fun x y z px py pz hit => tight_reply n x y z px py pz (cDiff.mp hit).1
  rw [finish,cDiff,live,cAnd,post_ok on,cOr,threat small on,
    hopBlack on (tight_reply n),hopBlack on tight]
  constructor
  · rintro ⟨⟨good,live⟩,safe⟩
    refine ⟨good,live.imp_right ?_,?_⟩
    · rintro ⟨v,h⟩;exact ⟨v,(b_step small on good.1 v).mp h⟩
    intro v mv
    obtain ⟨o,adj,m⟩ := (b_step small on good.1 v).mpr mv
    by_contra bad
    exact safe ⟨v,o,adj,cDiff.mpr ⟨m,bad⟩⟩
  · rintro ⟨good,live,all⟩
    refine ⟨⟨good,live.imp_right ?_⟩,?_⟩
    · rintro ⟨v,m⟩;exact ⟨v,(b_step small on good.1 v).mpr m⟩
    rintro ⟨v,o,adj,hit⟩
    obtain ⟨r,ne⟩ := cDiff.mp hit
    exact ne (all v ((b_step small on good.1 v).mp ⟨o,adj,r⟩))

theorem advance_ok {n a : ℕ} {w q b : Pt} (small : n ≤ 17) (on : Inside n w q b) :
    cell n (advance n a) w q b ↔ Start n w q b ∧
      ∃ W Q, WMove n w q b W Q ∧ cell n (finish n a) W Q b := by
  have clear (u : Pt) (p : pad n u) :
      cell n (space n) w u b ↔ OnBoard n u ∧ ¬(u=w ∨ u=b) := by
    rw [space_ok (padded on.1) p (padded on.2.2)]
    simp [Inside,on.1,on.2.2,ne_comm (a:=w)]
  have tight := tight_finish n a
  unfold advance
  rw [cAnd,start_ok small on,cOr,hopWhite on tight,
    sight (blocked:=fun u => u=w ∨ u=b) small on tight clear]
  constructor
  · rintro ⟨st,⟨v,ov,adj,hit⟩|⟨u,ou,hit,line⟩⟩
    · have g := ((finish_ok small ⟨ov,on.2.1,on.2.2⟩).mp hit).1
      have sep : ¬KAdj v b := by
        intro s;apply g.2.2.2;simp [KAdj,abs_le,Prod.ext_iff] at s ⊢;omega
      exact ⟨st,v,q,.inl ⟨rfl,ov,adj,g.1,Ne.symm g.2.2.1,sep⟩,hit⟩
    · have g := ((finish_ok small ⟨on.1,ou,on.2.2⟩).mp hit).1
      exact ⟨st,w,u,.inr ⟨rfl,ou,Ne.symm g.1,g.2.1,line⟩,hit⟩
  · rintro ⟨st,W,Q,mv,hit⟩
    refine ⟨st,?_⟩
    rcases mv with ⟨eq,ow,adj,_⟩|⟨eq,oq,_,_,line⟩
    · subst Q;exact .inl ⟨W,ow,adj,hit⟩
    · subst W;exact .inr ⟨Q,oq,hit,line⟩

theorem exactly {n : ℕ} (small : n ≤ 17) (k : ℕ) {w q b : Pt} (on : Inside n w q b) :
    cell n (won n k) w q b ↔ Start n w q b ∧ Win n k w q b := by
  induction k generalizing w q b with
  | zero => simp [won,cell,Win]
  | succ k ih =>
    rw [won,advance_ok small on]
    constructor
    · rintro ⟨st,W,Q,mv,hit⟩
      obtain ⟨ow,oq,_⟩ := KCentral.placed st mv
      obtain ⟨_,live,all⟩ := (finish_ok small ⟨ow,oq,on.2.2⟩).mp hit
      refine ⟨st,W,Q,mv,live,?_⟩
      intro v legal
      obtain ⟨after,win⟩ := (ih ⟨ow,oq,legal.1⟩).mp (all v legal)
      exact ⟨Ne.symm after.2.2.2.2.1,win⟩
    · rintro ⟨st,W,Q,mv,live,all⟩
      obtain ⟨ow,oq,ne,nb,wide⟩ := KCentral.placed st mv
      refine ⟨st,W,Q,mv,(finish_ok small ⟨ow,oq,on.2.2⟩).mpr ⟨?_,live,?_⟩⟩
      · refine ⟨ne,nb,?_,?_⟩
        · simp [Far,Prod.ext_iff] at wide ⊢;omega
        · simp [Far,KAdj,abs_le] at wide ⊢;omega
      intro v a
      obtain ⟨nc,win⟩ := all v a
      exact (ih ⟨ow,oq,a.1⟩).mpr ⟨KCentral.nextStart st mv a nc,win⟩

#print axioms exactly
end KQKLab.Matrix
