import GXPay
import FXData
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

local macro "alike" : tactic =>
  `(tactic| (refine ⟨.inr ⟨?_,?_⟩,?_,?_,?_⟩
             · simp [Box];omega
             · simp [Box]
             · intro b hb
               simp [DefenseLine,Box] at hb ⊢
               omega
             · simp <;> omega
             · simp <;> omega))

theorem along {x : ℤ} (hx : x ≤ -5) : LikeQ (x,-1) (5,-1) := by alike
theorem below {x : ℤ} (hx : x ≤ -6) : LikeQ (x,-2) (5,2) := by alike
theorem facing {x y : ℤ} (hx : x ≤ -6) (hy : x+y = -1) :
    LikeQ (x,y) (5,-6) := by alike
theorem facingTwo {x y : ℤ} (hx : x ≤ -7) (hy : x+y = -2) :
    LikeQ (x,y) (5,-7) := by alike

def endBad (p : Pt) : Bool := p == (2,-1) || p == (3,-1) || p == (4,-1)

private theorem finishNear : defend sheets 5 (1,5) (-3,-3) (-3,-2) := by
  refine shortPath (hs:=[]) (bad:=endBad) (by decide) (by decide) (by simp [Box])
    (likeSelf _) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp
  intro p P ray _ like bad
  simp only [endBad,Bool.or_eq_true,beq_iff_eq] at bad
  rcases bad with (e|e)|e <;>
    have := same_mark like e (by simp [Box]) <;> subst p <;> simp [DefenseLine] at ray

private theorem finishFar {x : ℤ} (hx : x ≤ -7) :
    defend sheets 5 (-1,4) (-1,-2) (x,-1) := by
  refine shortPath (hs:=[]) (bad:=fun p => p == (2,0))
    (by decide) (by decide) (by simp [Box]) (along (by omega))
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp
  intro p P ray _ like bad
  have := same_mark like (beq_iff_eq.mp bad) (by simp [Box])
  subst p; simp [DefenseLine] at ray;omega

/-- The finite exception list in the critical rank. The offending square
(1,-2) cannot be reached by jumping over the white king at (-2,-2). -/
def crossRank (P : Pt) : Bool :=
  P == (1,-2) || P == (-2,-1) || endBad P || (!small 4 P && P.2 == -1)

private theorem criticalSlide {x : ℤ} (hx : x ≤ -9 ∨ x = -3)
    (p P : Pt) (line : DefenseLine (x,-2) p) (pass : Pass (-2,-2) (x,-2) p)
    (like : LikeQ p P) (bad : crossRank P = true) :
    Escape (defend sheets) (4+1) (0,4) (-2,-2) p := by
  simp only [crossRank,endBad,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,
    Bool.not_eq_true',←Bool.not_eq_true,small_ok] at bad
  rcases bad with ((e|e)|((e|e)|e))|⟨far,y⟩
  · have := same_mark like e (by simp [Box]);subst p
    simp [Pass] at pass;omega
  · have := same_mark like e (by simp [Box]);subst p
    exact ⟨(1,1),by simp [KAdj,abs_le],by simp [Far],.inr ⟨by simp [DefenseLine],finishNear⟩⟩
  · have := same_mark like e (by simp [Box]);subst p;simp [DefenseLine] at line;omega
  · have := same_mark like e (by simp [Box]);subst p;simp [DefenseLine] at line;omega
  · have := same_mark like e (by simp [Box]);subst p;simp [DefenseLine] at line;omega
  · have py := (neg_mark like).2.mpr y
    have outside : ¬Box 4 p := by
      rcases like.1 with rfl|r
      · exact far
      · exact r.1
    obtain ⟨a,b⟩ := p; change b = -1 at py;subst b
    have ax : a ≤ -8 := by simp [Box,DefenseLine] at outside line;omega
    refine ⟨(-1,0),by simp [KAdj,abs_le],by simp [Far],.inr ⟨?_,?_⟩⟩
    · simp [DefenseLine];omega
    exact finishFar (x:=a-(-1)) (by omega)

theorem criticalRank {x : ℤ} (hx : x ≤ -9 ∨ x = -3) :
    defend sheets 4 (0,4) (-2,-2) (x,-2) := by
  have hit := criticalSlide hx
  have fly : flies sheets 4 (0,4) (-2,-2) crossRank = true := by decide +kernel
  rcases hx with m|rfl
  · refine shortPath (hs:=[]) (by decide) (by decide) (by simp [Box])
      (below (by omega)) (by decide +kernel) fly ?_ hit
    simp
  · refine shortPath (hs:=[]) (by decide) (by decide) (by simp [Box])
      (likeSelf _) (by decide +kernel) fly ?_ hit
    simp

#print axioms criticalRank
end KQKLab.Crest
