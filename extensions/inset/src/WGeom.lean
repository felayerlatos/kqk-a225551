-- Local read-only extraction of Proof/L40Geometry with its original rule dependencies.
import SolRules

namespace OMA.S_oeis_a225551.OddFinisher
open KnightRun Shared

abbrev Pt40 := ℤ × ℤ
abbrev rim40 (n : ℕ) : ℤ := (n:ℤ)-1

/-- State just after the queen has taken (u,v), with the black king
one file and two ranks farther from a1, and not yet on the far boundary. -/
def Copy40 (n : ℕ) (L u v : ℤ) : Prop :=
  L≤u ∧ 0≤v ∧ 2*L-1≤u+v ∧ u+1<rim40 n ∧ v+2<rim40 n

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

local macro "geo40" : tactic =>
  `(tactic| (simp [Copy40,rim40,OnBoard,KAdj,DefenseLine,Prod.ext_iff,abs_le] at * <;> omega))

/-- At an interior copying node every reply is one of the three actual
northeast, north and southeast king steps; none captures anything. -/
theorem menu40 {n : ℕ} {L u v : ℤ} {F : Pt40} (big : 4≤L)
    (pos : Copy40 n L u v) :
    BMove n (0,0) (u,v) (u+1,v+2) F ↔
      F=(u+1,v+3) ∨ F=(u+2,v+3) ∨ F=(u+2,v+1) := by
  constructor
  · intro m
    have adj := m.2.1
    have box : u≤F.1 ∧ F.1≤u+2 ∧ v+1≤F.2 ∧ F.2≤v+3 := by geo40
    have nq : F≠(u,v) := by geo40
    have off : ¬ DefenseLine (u,v) F := by
      intro ln
      have hit := centre_attack_leftBelow (w:=(0,0)) ln nq (Or.inl (by geo40))
      exact (m.2.2.2.2.resolve_left nq) hit
    have ne := Ne.symm adj.1
    geo40
  · intro reply
    rcases reply with rfl|rfl|rfl <;>
      exact ⟨by geo40,by geo40,by geo40,by geo40,
        Or.inr (centre_not_attacked (by geo40))⟩

theorem one40 {n : ℕ} {u v x y c d : ℤ} (dir : (c,d)∈dirs)
    (on : OnBoard n (u+c,v+d)) (nw : (u+c,v+d)≠(0,0))
    (nb : (u+c,v+d)≠(x,y)) :
    WMove n (0,0) (u,v) (x,y) (0,0) (u+c,v+d) := by
  refine Or.inr ⟨rfl,on,nw,nb,(c,d),dir,1,by decide,by simp,?_⟩
  intro j lo hi
  omega

abbrev half40 (n : ℕ) (p : Pt40) : Pt40 := (rim40 n-p.1,rim40 n-p.2)

private theorem halfWin40 {n k : ℕ} {w q b : Pt40} (h : Win n k w q b) :
    Win n k (half40 n w) (half40 n q) (half40 n b) :=
  swapWin (DeepArrival.FileMirror.rotateWin (swapWin (DeepArrival.FileMirror.rotateWin h)))

/-- First box-to-rail move, then the old full legal-release/pursuit
and actual checkmate proof. The outer bound need not be tight. -/
private theorem rail40 {n : ℕ} {u r x : ℤ} (size : 9≤n)
    (row : r=2 ∨ r=3)
    (rail : 3≤u+r-1 ∧ u+r-1<n ∧ 0≤x ∧ x+1≤u) :
    Win n (n+1) (rim40 n,rim40 n) (u,r) (x,0) := by
  have mv : WMove n (rim40 n,rim40 n) (u,r) (x,0)
      (rim40 n,rim40 n) (u+r-1,1) := by
    refine Or.inr ⟨rfl,by geo40,by geo40,by geo40,(1,-1),by decide,(r-1).toNat,by omega,?_,?_⟩
    · simp [Prod.ext_iff] <;> omega
    · intro j lo hi stop
      simp [rim40,Prod.ext_iff] at stop
      omega
  exact EdgeDeadline.landOnRail (k:=n) mv (by geo40) (by geo40)
    (by intro f _; exact ⟨by geo40,by geo40⟩)

/-- North arrival, also used for the northeast double-corner arrival. -/
theorem north40 {n : ℕ} {L u v x : ℤ} (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (pos : Copy40 n L u v) (edge : v+3=rim40 n)
    (xx : u+1≤x ∧ x≤rim40 n) :
    Win n (n+1) (0,0) (u,v) (x,v+3) := by
  have p := rail40 (n:=n) (u:=rim40 n-u) (r:=3) (x:=rim40 n-x)
    (by omega) (Or.inr rfl) (by geo40)
  have ew : half40 n (rim40 n,rim40 n) = (0,0) := by
    apply Prod.ext <;> dsimp [half40,rim40] <;> omega
  have eq : half40 n (rim40 n-u,3) = (u,v) := by
    apply Prod.ext <;> dsimp [half40,rim40] at * <;> omega
  have eb : half40 n (rim40 n-x,0) = (x,v+3) := by
    apply Prod.ext <;> dsimp [half40,rim40] at * <;> omega
  simpa only [ew,eq,eb] using halfWin40 p

/-- East arrival. The sum floor gives v≥1, so the rail landing is still
on board even after a full-length southeast zigzag. -/
theorem east40 {n : ℕ} {L u v y : ℤ} (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (pos : Copy40 n L u v) (edge : u+2=rim40 n)
    (yy : v+1≤y ∧ y≤rim40 n) :
    Win n (n+1) (0,0) (u,v) (u+2,y) := by
  have p := rail40 (n:=n) (u:=rim40 n-v) (r:=2) (x:=rim40 n-y)
    (by omega) (Or.inl rfl) (by geo40)
  have ps : Win n (n+1) (rim40 n,rim40 n) (2,rim40 n-v) (0,rim40 n-y) := swapWin p
  have ew : half40 n (rim40 n,rim40 n) = (0,0) := by
    apply Prod.ext <;> dsimp [half40,rim40] <;> omega
  have eq : half40 n (2,rim40 n-v) = (u,v) := by
    apply Prod.ext <;> dsimp [half40,rim40] at * <;> omega
  have eb : half40 n (0,rim40 n-y) = (u+2,y) := by
    apply Prod.ext <;> dsimp [half40,rim40] at * <;> omega
  simpa only [ew,eq,eb] using halfWin40 ps

#print axioms menu40
#print axioms north40
#print axioms east40
end OMA.S_oeis_a225551.OddFinisher
