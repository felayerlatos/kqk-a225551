import EXWall

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far black placed nextStart Mate ray pinned flankX)
namespace KQKLab.Wall
set_option maxHeartbeats 800000


private theorem rightRay {W q v : Pt} (same : W.1=q.1) (right : q.1<v.1)
    (line : DefenseLine q v) : Attacked W q v := by
  have path (t : ℤ) (d : (1,t) ∈ dirs)
      (y : v.2=q.2+↑(v.1-q.1).toNat*t) : Attacked W q v := by
    refine ⟨(1,t),d,(v.1-q.1).toNat,by omega,?_,?_⟩
    · exact Prod.ext (by simp;omega) y
    · intro j lo _ eq
      have x := congrArg Prod.fst eq
      simp at x
      omega
  unfold DefenseLine at line
  rcases line with h|h|h|h
  · omega
  · apply path 0 (by decide);simp;omega
  · apply path 1 (by decide);simp;omega
  · apply path (-1) (by decide);simp;omega

private theorem rankLast {n : ℕ} {w q b : Pt} (hn : 8 ≤ n) (st : Start n w q b)
    (far : w.2+2 ≤ b.2 ∨ b.2+2 ≤ w.2) (win : Win n 1 w q b) :
    (b.2+1=n ∧ w.2+2=b.2) ∨ (b.2=0 ∧ b.2+2=w.2) := by
  have swapped := swapStart st
  have victory := KnightRun.swapWin win
  rcases far with up|down
  · exact .inl (rimLast hn swapped up victory)
  · have rim := rimLast hn (rotStart swapped)
      (by simp [DeepArrival.FileMirror.rot];omega) (DeepArrival.FileMirror.rotateWin victory)
    simp [DeepArrival.FileMirror.rot] at rim
    right;omega

theorem eastTwoNear {n : ℕ} {w q b : Pt} (hn : 8 ≤ n) (st : Start n w q b)
    (edge : b.1+1=n) (wx : w.1+3=b.1) (qx : q.1+2=b.1)
    (trans : q.2=b.2+1 ∨ q.2=b.2-1) : ¬Win n 2 w q b := by
  rintro ⟨W,Q,m,live,all⟩
  have follow (v : Pt) (leg : BMove n W Q b v) : Start n W Q v ∧ Win n 1 W Q v :=
    ⟨nextStart st m leg (all v leg).1,(all v leg).2⟩
  by_cases slow : W.1+3 ≤ b.1
  · have nonmate : ¬Mate n W Q b := by
      intro mate
      have h := flankX (by omega) st.2.2.1 mate (.inl (by omega))
      omega
    have existsReply : ∃ v, BMove n W Q b v := by
      by_contra no
      exact nonmate ⟨live.resolve_right no,no⟩
    obtain ⟨v,leg⟩ := existsReply
    have adj := leg.2.1
    simp only [KAdj,abs_le] at adj
    obtain ⟨sv,win⟩ := follow v leg
    have rim := rimLast hn sv (by omega) win
    omega
  rcases m with km|qm
  · have eq := km.1
    subst Q
    have adj := km.2.2.1
    simp only [KAdj,abs_le] at adj
    have same : W.1=q.1 := by omega
    have clear : ¬DefenseLine q b := by unfold DefenseLine;omega
    obtain ⟨v,leg⟩ := live.resolve_left (centre_not_attacked clear)
    obtain ⟨sv,win⟩ := follow v leg
    have step := leg.2.1
    have inside := leg.1
    have ob := st.2.2.1
    simp [KAdj,abs_le,Prod.ext_iff,OnBoard] at step inside ob
    have no : ¬DefenseLine q v := by
      intro line
      exact (leg.2.2.2.2.resolve_left sv.2.2.2.2.1.symm) (rightRay same (by omega) line)
    unfold DefenseLine at no
    have f := KCentral.farStart sv
    unfold Far at f
    have rank := rankLast hn sv (by omega) win
    have ne := km.2.2.2.1
    simp [Prod.ext_iff] at ne
    omega
  · rw [qm.1] at slow;omega

#print axioms eastTwoNear
end KQKLab.Wall
