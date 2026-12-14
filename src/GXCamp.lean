import GXRoutes
import GXZero
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

open KCentral (depth black)
def anchor (m : ℕ) (c : ℤ) (V : Pt) : Prop :=
  (c=0 ∧ V=(1,1)) ∨ (c=1 ∧ V=(0,1)) ∨ (m=0 ∧ V=(1,1)) ∨
  (m=1 ∧ c=0 ∧ V=O)

def Camp (s m z : ℕ) (q b : Pt) : Prop :=
  (z=0 ∧ q=home s ∧ anchor m (phase s m) (rel s b)) ∨
  (1≤z ∧ park z (phase s m) (rel s b) (rel s q) = true ∧
    ∃ v, KAdj b v ∧ park z (1-phase s m) (rel s v) (rel s q) = true)

/-- The earliest unimpeded diagonal is the sole warm exception.
All other visits to the front enter the parity sheets or a detour. -/
def Delay (s m z : ℕ) (w : Pt) : Prop :=
  sm w ≤ 2*(s:ℤ)-3 ∨ (z=0 ∧ m+1=s ∧ rel s w=diagonal)

theorem campFacts {s m z : ℕ} {q b : Pt} (hs : 8 ≤ s) (a : Camp s m z q b) :
    bay z (phase s m) (rel s b) = true ∧ ¬DefenseLine q b := by
  rcases a with ⟨rfl,rfl,d⟩|⟨_,yes,_⟩
  · simp [anchor,Prod.ext_iff] at d
    simp [bay,Prod.ext_iff,DefenseLine];omega
  simp only [park,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,ray_ok] at yes
  refine ⟨yes.1.1,?_⟩
  have t := yes.1.2
  simp [DefenseLine] at t ⊢;omega

theorem diagonalCamp {s m : ℕ} {q b : Pt} (hs : 8 ≤ s)
    (a : Camp s m 0 q b) (fast : m+1=s) : q=home s ∧ rel s b=(1,1) := by
  rcases a with ⟨_,r,d⟩|⟨z,_⟩
  · refine ⟨r,?_⟩
    simp [anchor,phase,Prod.ext_iff] at d ⊢;omega
  omega

private theorem switchAnchor {s m : ℕ} {b : Pt} (d : anchor m (phase s m) (rel s b)) :
    ∃ v, KAdj b v ∧ anchor (m+1) (phase s (m+1)) (rel s v) := by
  rw [toggle]
  simp [anchor,Prod.ext_iff] at d
  have h : 0 ≤ phase s m ∧ phase s m ≤ 1 := by unfold phase;omega
  by_cases zero : phase s m = 0
  · refine ⟨((s:ℤ),(s:ℤ)+1),?_,?_⟩ <;>
      simp [anchor,KAdj,abs_le,Prod.ext_iff] <;> omega
  by_cases fst : m=0
  · refine ⟨((s:ℤ),(s:ℤ)),?_,?_⟩ <;>
      simp [anchor,KAdj,abs_le,Prod.ext_iff] <;> omega
  · refine ⟨((s:ℤ)+1,(s:ℤ)+1),?_,?_⟩ <;>
      simp [anchor,KAdj,abs_le,Prod.ext_iff] <;> omega

theorem kingCamp {s m z : ℕ} {q b : Pt} (h : Camp s m z q b) :
    ∃ v, KAdj b v ∧ Camp s (m+1) z q v := by
  rcases h with ⟨rfl,rfl,d⟩|⟨pos,a,v,adj,t⟩
  · obtain ⟨v,adj,hv⟩ := switchAnchor d
    exact ⟨v,adj,.inl ⟨rfl,rfl,hv⟩⟩
  · refine ⟨v,adj,.inr ⟨pos,?_,b,KCentral.adjFlip adj,?_⟩⟩
    · rwa [toggle]
    · rw [toggle,show 1-(1-phase s m)=phase s m by omega]
      exact a

theorem campMove {n s m z : ℕ} {w q b v : Pt} (big : 8 ≤ s ∧ 2*s ≤ n ∧ n ≤ 2*s+1)
    (cw : Delay s m z w) (adj : KAdj b v) (h : Camp s m z q v) : BMove n w q b v := by
  obtain ⟨berth,clear⟩ := campFacts big.1 h
  obtain ⟨box,lo⟩ := bay_box berth
  apply black _ adj _ (.inr clear)
  · simp [Box,OnBoard] at box ⊢;omega
  rcases cw with cold|⟨rfl,exactTime,W⟩
  · simp [sm,Far] at cold lo ⊢;omega
  have d := (diagonalCamp big.1 h exactTime).2
  simp [Prod.ext_iff,Far] at W d ⊢;omega

private theorem undoSeat (s : ℕ) (v : Pt) : rel s (absPt s v) = v := by simp [rel]

theorem queenCamp {n s m z : ℕ} {w q Q b : Pt}
    (hs : 8 ≤ s) (hz : z ≤ 2) (cw : sm w ≤ 2*(s:ℤ)-3)
    (h : Camp s m z q b) (diff : Q ≠ b) (on : OnBoard n Q) (line : DefenseLine q Q) :
    (KAdj b Q ∧ Far w Q) ∨ ∃ u, KAdj b u ∧ Camp s m (z+1) Q u := by
  have range : 0 ≤ phase s m ∧ phase s m ≤ 1 := by unfold phase;omega
  have neq : rel s Q ≠ rel s b := by simp [rel,Prod.ext_iff] at diff ⊢;omega
  have first : z=0 → (¬Box 6 (rel s Q) ∨ sm (rel s Q) = -1) ∧
      ((rel s Q).2=1 → (rel s Q).1 ≤ -8 ∨ (rel s Q).1 = -2) := by
    intro zero
    have eq : q=home s := by rcases h with a|a; exact a.2.1; omega
    subst q
    have mask := homeLine hs on line
    exact ⟨mask.1,mask.2.1⟩
  have last : z=2 → second (rel s b) (rel s q) = true ∧ DefenseLine (rel s q) (rel s Q) := by
    intro two;subst z
    rcases h with ⟨bad,_⟩|⟨_,p,_⟩
    · omega
    simp only [park,Bool.and_eq_true] at p
    exact ⟨p.2,by simp [DefenseLine] at line ⊢;omega⟩
  rcases shifts z _ _ _ _ hz range.1 range.2 (campFacts hs h).1 neq first last with
      ⟨adj,lo⟩|⟨u,v,adj,step,su,sv⟩
  · left
    refine ⟨?_,?_⟩
    · simp [KAdj,abs_le,Prod.ext_iff,rel] at adj ⊢;omega
    · simp [Far,sm] at cw lo ⊢;omega
  · refine .inr ⟨absPt s u,?_,.inr ⟨by omega,?_,absPt s v,?_,?_⟩⟩
    · simp [KAdj,abs_le,Prod.ext_iff,rel,absPt] at adj ⊢;omega
    · rwa [undoSeat]
    · simp [KAdj,abs_le,Prod.ext_iff,absPt] at step ⊢;omega
    · rwa [undoSeat]

private theorem campValid {n s : ℕ} {q b : Pt} {c : ℤ} (big : 8 ≤ s ∧ 2*s ≤ n ∧ n ≤ 2*s+1)
    (a : park 3 c (rel s b) (rel s q) = true) : Valid n s 3 q b := by
  have clean := third_clean a
  have e : sub (rel s q) (rel s b) = sub q b := by simp [sub]
  rw [e] at clean
  simp only [park,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,ray_ok] at a
  have box := (bay_box a.1.1).1
  have off := a.1.2
  refine ⟨?_,clean,?_⟩
  · simp [Box,OnBoard] at box ⊢;omega
  · simp [DefenseLine] at off ⊢;omega

theorem leaveCamp {n s m : ℕ} {q b : Pt} (big : 8 ≤ s ∧ 2*s ≤ n ∧ n ≤ 2*s+1)
    (a : Camp s m 3 q b) : Rest n s 3 q b := by
  rcases a with ⟨bad,_⟩|⟨_,p,v,adj,t⟩
  · omega
  exact ⟨campValid big p,v,adj,campValid big t⟩

#print axioms queenCamp
#print axioms leaveCamp
end KQKLab.Crest
