import MWColdRoute
import MWPlay
import MWFinite

/-! Conditional transfer to A225551. LocalGoal is deliberately an input; a
program checking a numerical chart does not provide a proof term. -/
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt sm Far depth placed nextStart black)
open KQKLab.Cold KQKLab.Local
open OMA.S_oeis_a225551.OddWitness
open private least39 isLeast39 depths39 boundDepth39 from WValue
namespace KQKLab.Result
/-- Isolate the supremum argument from the game. A non-win alone would not suffice. -/
theorem from_game {n T : ℕ} {w q b : ℤ × ℤ} (legal : Start n w q b)
    (won : ∃ k, Win n k w q b) (slow : ¬Win n T w q b) : T+1 ≤ a n := by
  have least := isLeast39 won
  have mem : least39 n w q b ∈ depths39 n := ⟨w,q,b,legal,least⟩
  have hi : least39 n w q b ≤ a n := le_csSup (boundDepth39 n) mem
  have lo : T < least39 n w q b := by
    by_contra bad
    exact slow (KnightRun.liftBudget (show Win n (least39 n w q b) w q b from least.1) (by omega))
  omega

end KQKLab.Result

namespace KQKLab.Play
set_option maxHeartbeats 700000

theorem separated {n s z : ℕ} {w q b : Pt} (cw : InCold s w) (safe : Safe n s z q b) : Far w b := by
  have a := safe.2.1
  simp [InCold,sm,Far] at cw a ⊢;omega

theorem early {n s k m z : ℕ} {w q b : Pt}
    (big : 9 ≤ n ∧ 2*s ≤ n ∧ n ≤ 2*s+1) (st : Start n w q b)
    (x : w.1 ≤ (m:ℤ)) (y : w.2 ≤ (m:ℤ))
    (clk : k+m+z+7+s=2*n) (safe : Safe n s z q b)
    (win : Win n k w q b) : depth n 1 b := by
  have d := distanceClock (by omega) st win
  obtain ⟨on,l,_,i,j,_⟩ := safe
  simp only [max_le_iff,abs_le] at d
  simp [depth,OnBoard,sm] at on l ⊢;omega

theorem coldClock {G : Policy} (proof : Certified G)
    {n s k m z : ℕ} {w q b : Pt}
    (big : 9 ≤ n ∧ 2*s ≤ n ∧ n ≤ 2*s+1) (st : Start n w q b) (cw : InCold s w)
    (x : w.1 ≤ (m:ℤ)) (y : w.2 ≤ (m:ℤ))
    (clk : k+m+z+7+s=2*n) (pair : Pair n s z q b) : ¬Win n k w q b := by
  induction k generalizing m z w q b with
  | zero => exact id
  | succ k ih =>
    intro win
    have inner := early big st x y clk pair.1 win
    obtain ⟨W,Q,mv,_,all⟩ := win
    obtain ⟨ow,oq,ne,diff,far⟩ := placed st mv
    have rest (u : Pt) (a : BMove n W Q b u) := nextStart st mv a (all u a).1
    rcases mv with km|qm
    · have eq := km.1
      subst Q
      have dist := km.2.2.1
      simp only [KAdj,abs_le] at dist
      have i : W.1 ≤ ((m+1:ℕ):ℤ) := by omega
      have j : W.2 ≤ ((m+1:ℕ):ℤ) := by omega
      by_cases still : InCold s W
      · obtain ⟨seat,r,u,ad,v,free⟩ := pair
        have leg := black v.1 ad (separated still v) (.inr free)
        exact ih (rest u leg) still i j (z:=z) (by omega)
          ⟨v,free,b,KCentral.adjFlip ad,seat,r⟩ (all u leg).2
      · have low : 2*(s:ℤ)-1 ≤ sm W := by unfold InCold at still;omega
        have high : sm W ≤ 2*(s:ℤ) := by unfold InCold sm at cw;unfold sm;omega
        obtain ⟨u,leg,opt⟩ := enter proof big pair.1 pair.2.1 inner far ne i j low high
        obtain ⟨nc,good⟩ := all u leg
        have e : s≤m+1 := by unfold sm at low;omega
        exact hotClock proof big (rest u leg) (by omega) (by omega) (opt.resolve_left nc) good
    · have eq := qm.1
      subst W
      rcases coldRoute big cw pair.1 inner diff with ⟨adj,f⟩|⟨u,v,ad,step,su,sv,free,line⟩
      · exact (all Q (black oq adj f (.inl rfl))).1 rfl
      have leg := black su.1 ad (separated cw su) (.inr free)
      exact ih (rest u leg) cw x y (z:=z+1) (by omega) ⟨su,free,v,step,sv,line⟩ (all u leg).2

theorem startPair {n s : ℕ} (big : 9 ≤ n ∧ 2*s ≤ n ∧ n ≤ 2*s+1) :
    Pair n s 0 (1,0) ((s:ℤ)+1,(s:ℤ)+1) := by
  refine ⟨?_,?_,((s:ℤ),(s:ℤ)+1),?_,?_,?_⟩ <;>
    simp [Safe,sm,OnBoard,DefenseLine,KAdj,abs_le,Prod.ext_iff] <;> omega

theorem rootExclusion (localGoal : LocalGoal) {s : ℕ} (big : 4 ≤ s) :
    ¬Win (2*s+1) (3*s-5) (0,0) (1,0) ((s:ℤ)+1,(s:ℤ)+1) := by
  obtain ⟨G,cert⟩ := localGoal
  have legal := (Board.finite (s:=s) (n:=2*s+1) (by omega) (by omega)).1
  have dim : 9 ≤ 2*s+1 ∧ 2*s ≤ 2*s+1 ∧ 2*s+1 ≤ 2*s+1 := by omega
  exact coldClock cert dim legal (by simp [InCold,sm];omega)
    (m:=0) (by simp) (by simp) (by omega) (startPair dim)

theorem oddLower (localGoal : LocalGoal) {s : ℕ} (big : 4 ≤ s) :
    3*s-4 ≤ a (2*s+1) := by
  obtain ⟨legal,won⟩ := Board.finite (s:=s) (n:=2*s+1) (by omega) (by omega)
  have bound := Result.from_game legal won (rootExclusion localGoal big)
  omega

theorem ifLocal75 (localGoal : LocalGoal) : 107 ≤ a 75 :=
  oddLower (s:=37) localGoal (by decide)

#print axioms coldClock
#print axioms oddLower
#print axioms ifLocal75
end KQKLab.Play
