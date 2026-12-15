import FXHot
import FXColdRoute
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest

open KCentral (placed depth nextStart black)
open KQKLab.Play
set_option maxHeartbeats 1000000

private theorem distant {n s z : ℕ} {w q b : Pt}
    (cold : sm w ≤ 2*(s:ℤ)-3) (valid : Valid n s z q b) : Far w b := by
  have lo := valid.2.1.1.1
  simp [sm,Far] at cold lo ⊢;omega

private theorem innerBoard {n s k m z : ℕ} {w q b : Pt}
    (big : 8 ≤ s ∧ 2*s ≤ n ∧ n ≤ 2*s+1) (st : Start n w q b)
    (x : w.1 ≤ (m:ℤ)) (y : w.2 ≤ (m:ℤ)) (clk : k+m+z+4+s=2*n)
    (valid : Valid n s z q b) (win : Win n k w q b) : depth n 1 b := by
  have d := distanceClock (by omega) st win
  obtain ⟨on,reg,_⟩ := valid
  simp only [max_le_iff,abs_le] at d
  simp [depth,OnBoard,Clean,Ridge.Regular,sm] at on reg ⊢;omega

theorem lateClock {M : Pack} (ok : Grid M) (fence : Fence M)
    {n s k m z : ℕ} {w q b : Pt}
    (big : 8 ≤ s ∧ 2*s ≤ n ∧ n ≤ 2*s+1) (st : Start n w q b)
    (hz : 3 ≤ z) (cw : sm w ≤ 2*(s:ℤ)-3)
    (x : w.1 ≤ (m:ℤ)) (y : w.2 ≤ (m:ℤ))
    (clk : k+m+z+4+s=2*n) (pair : Rest n s z q b) : ¬Win n k w q b := by
  induction k generalizing m z w q b with
  | zero => exact id
  | succ k ih =>
    intro win
    have inner := innerBoard big st x y clk pair.1 win
    obtain ⟨W,Q,mv,_,all⟩ := win
    obtain ⟨_,oq,ne,diff,far⟩ := placed st mv
    have rest (u : Pt) (a : BMove n W Q b u) := nextStart st mv a (all u a).1
    rcases mv with km|qm
    · have eq := km.1
      subst Q
      have dist := km.2.2.1
      simp only [KAdj,abs_le] at dist
      have i : W.1 ≤ ((m+1:ℕ):ℤ) := by omega
      have j : W.2 ≤ ((m+1:ℕ):ℤ) := by omega
      by_cases still : sm W ≤ 2*(s:ℤ)-3
      · obtain ⟨seat,u,adj,v⟩ := pair
        have leg := black v.1 adj (distant still v) (.inr v.2.2)
        exact ih (rest u leg) hz still i j (by omega)
          ⟨v,b,KCentral.adjFlip adj,seat⟩ (all u leg).2
      · have low : 2*(s:ℤ)-2 ≤ sm W := by omega
        have high : sm W ≤ 2*(s:ℤ)-1 := by unfold sm at cw ⊢;omega
        have clear := pair.1.2.2
        have esc : Escape (Ridge.Active (M (stage k))) ((m:ℤ)+1-s+z+2) (sum s W b) (sub W b) (sub q b) := by
          have e1 : plus (rel s W) (rel s b) = sum s W b := by
            simp [plus,sum,Prod.ext_iff];omega
          have e2 : sub (rel s W) (rel s b) = sub W b := by simp [sub]
          rw [←e1,←e2]
          refine late ok (stage k) (a:=(m:ℤ)+1-s) hz ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ pair.1.2.1
          · unfold sm at low;omega
          · simp;omega
          · simp;omega
          · simp [sm] at low ⊢;omega
          · simp [sm] at high ⊢;omega
          · rw [e2];simp [Far] at far ⊢;omega
          · simp [DefenseLine] at clear ⊢;omega
          · rw [e2];simp [Prod.ext_iff,sub] at ne ⊢;omega
        obtain ⟨u,leg,opt⟩ := transport inner esc
        obtain ⟨nc,good⟩ := all u leg
        have early : -1 ≤ (m:ℤ)+1-s := by unfold sm at low;omega
        exact hold ok fence big (rest u leg) (by omega) (by omega) (opt.resolve_left nc) good
    · have eq := qm.1
      subst W
      rcases lateRoute big hz cw pair.1 inner diff with ⟨adj,f⟩|⟨u,v,adj,step,su,sv,free,line⟩
      · exact (all Q (black oq adj f (.inl rfl))).1 rfl
      have a : Valid n s (z+1) Q u := ⟨su.1,su.2,free⟩
      have leg := black su.1 adj (distant cw a) (.inr free)
      exact ih (rest u leg) (z:=z+1) (by omega) cw x y (by omega)
        ⟨a,v,step,sv.1,sv.2,line⟩ (all u leg).2

#print axioms lateClock
end KQKLab.Crest
