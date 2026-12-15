import WValue

/- Adapted from KQK-A225551/credit-switch49-win/WGeom.lean and WFinite.lean
   (Proof/L40Geometry and Proof/L40Win). The copy invariant and rail finish
   are unchanged; the rim may be either 2L or 2L−1. -/
open OMA.S_oeis_a225551
open OMA.S_oeis_a225551.OddFinisher
open private rail40 halfWin40 from WGeom

namespace KQKLab.Board
open KnightRun Shared

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private def meter40 (n : ℕ) (u v : ℤ) : ℤ :=
  3*rim40 n-6-(2*u+v)

local macro "geo40" : tactic =>
  `(tactic| (simp [Copy40,meter40,rim40,OnBoard,KAdj,DefenseLine,Prod.ext_iff,abs_le] at * <;> omega))

/-- North arrival, also used for the northeast double-corner arrival. -/
private theorem north {n : ℕ} {L u v x : ℤ} (board : 9 ≤ n ∧ 2*L ≤ (n:ℤ) ∧ (n:ℤ) ≤ 2*L+1) (_big : 4≤L)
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
private theorem east {n : ℕ} {L u v y : ℤ} (board : 9 ≤ n ∧ 2*L ≤ (n:ℤ) ∧ (n:ℤ) ≤ 2*L+1) (_big : 4≤L)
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

/-- One unit of fuel for the present White move. The budget reserved
for the rail is at least n+1 regardless of the last choice of Black. -/
private theorem copyWins {n : ℕ} {L : ℤ} (board : 9 ≤ n ∧ 2*L ≤ (n:ℤ) ∧ (n:ℤ) ≤ 2*L+1) (big : 4≤L)
    (fuel : ℕ) {u v : ℤ} {q : Pt40} (pos : Copy40 n L u v)
    (clock : meter40 n u v≤(fuel:ℤ))
    (first : WMove n (0,0) q (u+1,v+2) (0,0) (u,v)) :
    Win n (n+1+fuel) (0,0) q (u+1,v+2) := by
  induction fuel generalizing u v q with
  | zero => geo40
  | succ fuel ih =>
    have tailBudget : n+1≤n+1+fuel := Nat.le_add_right _ _
    have spec (F : Pt40) := menu40 (F:=F) big pos
    refine ⟨_,_,first,Or.inr ⟨(u+2,v+3),(spec (u+2,v+3)).mpr (Or.inr (Or.inl rfl))⟩,?_⟩
    intro F reply
    rcases (spec F).mp reply with rfl|rfl|rfl
    · refine ⟨by geo40,?_⟩
      by_cases atTop : v+3=rim40 n
      · exact liftBudget (north board big pos atTop (by geo40)) tailBudget
      · have mv : WMove n (0,0) (u,v) (u+1,v+3) (0,0) (u,v+1) := by
          simpa using one40 (n:=n) (u:=u) (v:=v) (x:=u+1) (y:=v+3)
            (c:=0) (d:=1) (by decide) (by geo40) (by geo40) (by geo40)
        have next := ih (u:=u) (v:=v+1) (by geo40) (by geo40)
          (by convert mv using 1 <;> (simp [Prod.ext_iff] <;> omega))
        convert next using 1 <;> (simp [Prod.ext_iff] <;> omega)
    · refine ⟨by geo40,?_⟩
      by_cases atTop : v+3=rim40 n
      · exact liftBudget (north board big pos atTop (by geo40)) tailBudget
      by_cases atEast : u+2=rim40 n
      · exact liftBudget (east board big pos atEast (by geo40)) tailBudget
      · have mv : WMove n (0,0) (u,v) (u+2,v+3) (0,0) (u+1,v+1) :=
          one40 (c:=1) (d:=1) (by decide) (by geo40) (by geo40) (by geo40)
        have next := ih (u:=u+1) (v:=v+1) (by geo40) (by geo40)
          (by convert mv using 1 <;> (simp [Prod.ext_iff] <;> omega))
        convert next using 1 <;> (simp [Prod.ext_iff] <;> omega)
    · refine ⟨by geo40,?_⟩
      by_cases atEast : u+2=rim40 n
      · exact liftBudget (east board big pos atEast (by geo40)) tailBudget
      · have mv : WMove n (0,0) (u,v) (u+2,v+1) (0,0) (u+1,v-1) := by
          simpa [sub_eq_add_neg] using one40 (n:=n) (u:=u) (v:=v) (x:=u+2) (y:=v+1)
            (c:=1) (d:= -1) (by decide) (by geo40) (by geo40) (by geo40)
        have next := ih (u:=u+1) (v:=v-1) (by geo40) (by geo40)
          (by convert mv using 1 <;> (simp [Prod.ext_iff] <;> omega))
        convert next using 1 <;> (simp [Prod.ext_iff] <;> omega)

private theorem firstCopy {n : ℕ} {L : ℤ} (board : 9 ≤ n ∧ 2*L ≤ (n:ℤ) ∧ (n:ℤ) ≤ 2*L+1) (big : 4≤L) :
    WMove n (0,0) (1,0) (L+1,L+1) (0,0) (L,L-1) := by
  refine Or.inr ⟨rfl,by geo40,by geo40,by geo40,(1,1),by decide,(L-1).toNat,by omega,?_,?_⟩
  · simp [Prod.ext_iff] <;> omega
  · intro j lo hi stop
    simp [Prod.ext_iff] at stop
    omega

theorem finite {n s : ℕ} (hn : 9 ≤ n) (size : 2*s ≤ n ∧ n ≤ 2*s+1) :
    Start n (0,0) (1,0) ((s:ℤ)+1,(s:ℤ)+1) ∧
    ∃ k, Win n k (0,0) (1,0) ((s:ℤ)+1,(s:ℤ)+1) := by
  constructor
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,centre_not_attacked ?_⟩ <;> geo40
  have board : 9 ≤ n ∧ 2*(s:ℤ) ≤ (n:ℤ) ∧ (n:ℤ) ≤ 2*(s:ℤ)+1 := by omega
  have big : 4 ≤ (s:ℤ) := by omega
  have mv := firstCopy board big
  have win := copyWins board big (3*(s:ℤ)-5).toNat (u:=s) (v:=(s:ℤ)-1)
    (by geo40) (by geo40) (by convert mv using 1 <;> (simp [Prod.ext_iff] <;> omega))
  rw [show (s:ℤ)-1+2 = (s:ℤ)+1 by omega] at win
  exact ⟨_,win⟩

#print axioms finite
end KQKLab.Board
