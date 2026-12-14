import GXCross
import FXCold
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

open KCentral (black placed nextStart)
open KQKLab.Play

private theorem lastDiagonal {s m z : ℕ} {w q b W : Pt}
    (hs : 8 ≤ s) (h : Camp s m z q b) (cw : Delay s m z w)
    (dist : KAdj w W) (far : Far W b) : sm W ≤ 2*(s:ℤ)-1 := by
  simp only [KAdj,abs_le] at dist
  rcases cw with cold|⟨rfl,t,d⟩
  · unfold sm at cold ⊢;omega
  have v := (diagonalCamp hs h t).2
  simp [Prod.ext_iff,Far,sm] at v d far ⊢;omega

theorem ramp (ok : Grid sheets) (fence : Fence sheets)
    {n s k m z : ℕ} {w q b : Pt}
    (big : 8 ≤ s ∧ 2*s ≤ n ∧ n ≤ 2*s+1) (st : Start n w q b)
    (cw : Delay s m z w) (x : w.1 ≤ (m:ℤ)) (y : w.2 ≤ (m:ℤ))
    (clk : k+m+z+4+s=2*n) (hz : z ≤ 2) (h : Camp s m z q b) :
    ¬Win n k w q b := by
  induction k generalizing m z w q b with
  | zero => exact id
  | succ k ih =>
    rintro ⟨W,Q,mv,_,all⟩
    obtain ⟨_,oq,ne,diff,far⟩ := placed st mv
    have rest (u : Pt) (a : BMove n W Q b u) := nextStart st mv a (all u a).1
    have box := (bay_box (campFacts big.1 h).1).1
    rcases mv with km|qm
    · have eq := km.1
      subst Q
      have dist := km.2.2.1
      have upper := lastDiagonal big.1 h cw dist far
      simp only [KAdj,abs_le] at dist
      have i : W.1 ≤ ((m+1:ℕ):ℤ) := by omega
      have j : W.2 ≤ ((m+1:ℕ):ℤ) := by omega
      by_cases still : Delay s (m+1) z W
      · obtain ⟨u,adj,next⟩ := kingCamp h
        have leg := campMove big still adj next
        exact ih (rest u leg) still i j (by omega) hz next (all u leg).2
      have low : 2*(s:ℤ)-2 ≤ sm W := by unfold Delay at still;omega
      have enough : 0 ≤ (m:ℤ)+1-s+z := by
        by_contra bad
        apply still;right
        simp [Prod.ext_iff,sm] at low ⊢;omega
      have escape := cross big.1 hz h i j low upper far ne enough
      exact stopHere ok fence big box (by omega) escape
        (fun u a => ⟨(all u a).1,rest u a,(all u a).2⟩)
    · have eq := qm.1
      subst W
      have line := queenLine qm.2.2.2.2
      rcases cw with cold|⟨rfl,t,d⟩
      · rcases queenCamp big.1 hz cold h diff oq line with ⟨adj,f⟩|⟨u,adj,next⟩
        · exact (all Q (black oq adj f (.inl rfl))).1 rfl
        have leg := campMove big (.inl cold) adj next
        by_cases last : z=2
        · subst z
          exact lateClock ok fence big (rest u leg) (z:=3) (by decide) cold x y
            (by omega) (leaveCamp big next) (all u leg).2
        exact ih (rest u leg) (m:=m) (z:=z+1) (.inl cold) x y (by omega) (by omega)
          next (all u leg).2
      obtain ⟨rfl,v⟩ := diagonalCamp big.1 h t
      have escape : Escape (defend sheets) 2 (sum s w b) (sub w b) (sub Q b) := by
        have e1 : plus (rel s w) (rel s b) = sum s w b := by simp [plus,sum,Prod.ext_iff];omega
        have e2 : sub (rel s w) (rel s b) = sub w b := by simp [sub]
        have e3 : sub (rel s Q) (rel s b) = sub Q b := by simp [sub]
        rw [←e1,←e2,←e3,d,v]
        exact fastResponse big.1 oq line
      exact stopHere ok fence big box (by omega) escape
        (fun u a => ⟨(all u a).1,rest u a,(all u a).2⟩)

theorem slow (ok : Grid sheets) (fence : Fence sheets)
    {n s : ℕ} (big : 8 ≤ s ∧ 2*s ≤ n ∧ n ≤ 2*s+1) :
    ¬Win n (2*n-4-s) (0,0) (0,2*(s:ℤ)-1) ((s:ℤ)+1,(s:ℤ)+1) := by
  have st := (Board.launchWin (n:=n) (s:=s) (by omega) big.2).1
  apply ramp ok fence big st (m:=0) (z:=0)
  · left;simp [sm];omega
  · simp
  · simp
  · omega
  · decide
  · exact .inl ⟨rfl,rfl,.inr (.inr (.inl ⟨rfl,by simp [rel]⟩))⟩

#print axioms ramp
#print axioms slow
end KQKLab.Crest
