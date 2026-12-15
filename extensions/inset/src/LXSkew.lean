import LXSkewData
import KXSlant
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

/-! The offset diagonal is kept literally, not clipped. With h=1 or 2
black plies since the anchor, the anchor still has seven ranks of room.
Every invocation below is against a post-white, all-response mask. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open KCentral (depth)

private theorem deploy {n k r : ℕ} {w q b a d : Pt} {i j c : ℤ}
    (hn : 18≤n) (st : Start n w q b) (pos : 2*a.1=(n:ℤ)+2 ∧ 2*a.2=(n:ℤ)+2)
    (sl : Skew (sub q a)) (wk : sub w a=(j,j)) (js : -2≤j ∧ j≤ -1)
    (disp : sub b a=d) (bd : Box 2 d) (t : -2≤i ∧ i≤3)
    (time : -11+r≤c) (pay : (n:ℤ)-1+c≤k) (ok : warp j d c r i=true) :
    Win n k w q b := by
  simp only [Prod.ext_iff,Box] at wk disp bd
  have mv := along_skew hn st pos (by omega) sl t
  refine atAfter (x:=increment (3,3) d) hn st ?_ ?_ ?_ time pay mv ?_ ?_
  · simp only [doubled,increment,Prod.ext_iff];omega
  · simp only [Box,increment];omega
  · simp only [depth,Nat.cast_ofNat];omega
  · simp only [Box];omega
  refine atSpot ?_ ?_ ?_ ok
  · simp only [Box];omega
  · simp only [Prod.ext_iff];omega
  apply congrArg crop
  simp only [Prod.ext_iff];omega

private theorem skew_end {n k : ℕ} {w q b a : Pt} (hn : 18≤n) (st : Start n w q b)
    (pos : 2*a.1=(n:ℤ)+2 ∧ 2*a.2=(n:ℤ)+2) (sl : Skew (sub q a))
    (wk : sub w a=(-1,-1)) (bd : Box 2 (sub b a)) (inside : reach2 (sub b a)=true)
    (pay : (n:ℤ)-1-3≤k) : Win n k w q b := by
  by_cases ne : sub b a=(2,0)
  · simp only [Prod.ext_iff] at wk ne
    refine redeem hn st ?_ (by simp [Box]) (by decide) pay ?_ ?_ (insideQ ?_) wideOpen
    all_goals simp only [Box,doubled,Prod.ext_iff];omega
  apply deploy hn st pos sl wk (by decide) rfl bd (slot_range (sub b a)) _ pay (slot_ok bd inside ne)
  split <;> decide

private theorem skew_chase {n k : ℕ} {w q b a : Pt} (hn : 18≤n) (st : Start n w q b)
    (pos : 2*a.1=(n:ℤ)+2 ∧ 2*a.2=(n:ℤ)+2) (sl : Skew (sub q a))
    (wk : sub w a=(-2,-2)) (adj : KAdj a b) (pay : (n:ℤ)-1-2≤k) :
    Win n k w q b := by
  by_cases A : sub b a=(-1,0)
  · exact deploy hn st pos sl wk (by decide) A (by simp [Box]) (by decide)
      (by decide) pay firstA
  by_cases B : sub b a=(-1,1)
  · exact deploy hn st pos sl wk (by decide) B (by simp [Box]) (by decide)
      (by decide) pay firstB
  have wk' := wk
  simp only [Prod.ext_iff] at wk'
  have notOn := off_skew st (by omega : a.1=a.2) (by omega) sl
  have far := KCentral.farStart st
  have cases3 : sub b a=(0,1) ∨ sub b a=(1,-1) ∨ sub b a=(1,1) := by
    simp only [KAdj,abs_le,ne_eq,Prod.ext_iff,Far] at A B adj far ⊢;omega
  let u : Pt := (a.1-1,a.2-1)
  have sl' := sl
  simp only [Skew] at sl'
  have safe : Far q b := by
    simp only [KAdj,abs_le,Far] at adj ⊢;omega
  have room : depth n 1 b := by
    simp only [KAdj,abs_le,depth] at adj ⊢;omega
  have mv : WMove n w q b u q := by
    refine .inl ⟨rfl,?_⟩
    simp only [u,OnBoard,KAdj,ne_eq,Prod.ext_iff,abs_le] at cases3 ⊢
    omega
  cases k with
  | zero => omega
  | succ k =>
    apply safe_interior hn st room mv safe
    intro v move sv
    have out := off_skew sv (by omega : a.1=a.2) (by dsimp [u];omega) sl
    have guard := KCentral.farStart sv
    apply skew_end hn sv pos sl (by simp [u]) _ _ (by omega)
    · simp only [KAdj,abs_le,Box] at adj move ⊢;omega
    · rw [reach2,decide_eq_true_eq]
      simp only [u,Far,KAdj,abs_le,ne_eq,Prod.ext_iff] at guard move cases3 ⊢
      have diag : a.1=a.2 := by omega
      clear *- guard move cases3 out diag
      rcases cases3 with t|t|t <;> omega

theorem skew_win {n k : ℕ} {w q b : Pt} (hn : 18≤n) (st : Start n w q b)
    (pos : 2*b.1=(n:ℤ)+2 ∧ 2*b.2=(n:ℤ)+2) (wk : sub w b=(-2,-2))
    (tail : 5≤|q.1-b.1| ∧ 5≤|q.2-b.2|) (pay : (n:ℤ)-1-1≤k) :
    Win n k w q b := by
  obtain ⟨p,mv,angled⟩ := skew_start hn st pos wk tail
  have safe : Far p b := by
    simp only [Far,Skew,Prod.fst_swap,Prod.snd_swap] at angled ⊢;omega
  cases k with
  | zero => omega
  | succ k =>
    apply safe_interior hn st (by simp [depth];omega) mv safe
    intro v a sv
    rcases angled with sl|sl
    · exact skew_chase hn sv pos sl wk a (by omega)
    apply trans_back
    exact skew_chase (a:=b.swap) hn (trans_start sv) ⟨pos.2,pos.1⟩ sl
      (congrArg Prod.swap wk) (by simp [KAdj,abs_le,Prod.ext_iff] at a ⊢;omega) (by omega)

theorem line_win {n k : ℕ} {w q b : Pt} (hn : 18≤n) (st : Start n w q b)
    (pos : 2*b.1=(n:ℤ) ∧ 2*b.2=(n:ℤ)-2) (wk : sub w b=(-2,-1))
    (tail : crop (sub q b)=(-2,-6)) (pay : (n:ℤ)-1≤k) : Win n k w q b := by
  obtain ⟨p,mv,eq⟩ := restore_line hn st pos wk tail
  refine atAfter (x:=(1,-1)) (r:=0) (c:=0) hn st (by simp [doubled];omega)
    (by simp [Box]) (by simp [depth];omega) (by decide) (by omega) mv
    (by rw [wk];simp [Box]) ?_
  obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp singleLine
  rcases eq with e|e
  · exact atSpot (by rw [wk];simp [Box]) wk e s
  exact atSpot (by rw [wk];simp [Box]) wk e t

#print axioms skew_win
#print axioms line_win
end KQKLab.Push
