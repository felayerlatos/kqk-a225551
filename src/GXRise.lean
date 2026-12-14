import GXEnd
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private theorem finishStep {x : ℤ} (h : x ≤ -9 ∨ x = -3) :
    Escape (defend sheets) 4 (0,3) (-2,-1) (x,-1) := by
  refine ⟨(0,1),by simp [KAdj,abs_le],by simp [Far],.inr ⟨?_,criticalRank (x:=x-0) (by omega)⟩⟩
  simp [DefenseLine];omega

theorem stepUp {x : ℤ} (h : x ≤ -9 ∨ x = -3) :
    defend sheets 3 (0,2) (-2,-2) (x,-1) := by
  have a := finishStep h
  have fly : flies sheets 3 (0,2) (-2,-2) (fun _ => false) = true := by decide +kernel
  rcases h with d|rfl
  · refine shortPath (hs:=[(-2,-1)]) (by decide) (by decide) (by simp [Box])
      (along (by omega)) (by decide +kernel) fly ?_ ?_
    · intro u m;simp at m;subst u;exact a
    · simp
  · refine shortPath (hs:=[(-2,-1)]) (by decide) (by decide) (by simp [Box])
      (likeSelf _) (by decide +kernel) fly ?_ ?_
    · intro u m;simp at m;subst u;exact a
    · simp

theorem stepOver {x : ℤ} (h : x ≤ -9 ∨ x = -3) :
    defend sheets 3 (1,2) (-1,-2) (x,-1) := by
  have a := finishStep h
  have fly : flies sheets 3 (1,2) (-1,-2) (fun p => p == (2,0)) = true := by decide +kernel
  have ok (p P : Pt) (line : DefenseLine (x,-1) p) (_ : Pass (-1,-2) (x,-1) p)
      (like : LikeQ p P) (bad : (P == (2,0)) = true) :
      Escape (defend sheets) (3+1) (1,2) (-1,-2) p := by
    have := same_mark like (beq_iff_eq.mp bad) (by simp [Box])
    subst p;simp [DefenseLine] at line;omega
  rcases h with d|rfl
  · refine shortPath (hs:=[(-2,-1)]) (by decide) (by decide) (by simp [Box])
      (along (by omega)) (by decide +kernel) fly ?_ ok
    intro u m;simp at m;subst u;exact a
  · refine shortPath (hs:=[(-2,-1)]) (by decide) (by decide) (by simp [Box])
      (likeSelf _) (by decide +kernel) fly ?_ ok
    intro u m;simp at m;subst u;exact a

theorem stepWide {x y : ℤ} (hx : x ≤ -7) (hy : x+y = -2) :
    defend sheets 3 (1,2) (-1,-2) (x,y) := by
  refine shortPath (hs:=[]) (bad:=fun p => p == (2,0))
    (by decide) (by decide) (by simp [Box]) (facingTwo hx hy)
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp
  intro p P line _ like bad
  have := same_mark like (beq_iff_eq.mp bad) (by simp [Box])
  subst p;simp [DefenseLine] at line;omega

theorem stepLeft {x : ℤ} (hx : x ≤ -7) : defend sheets 3 (-1,1) (1,-3) (x,-1) := by
  refine shortPath (hs:=[]) (bad:=fun _ => false)
    (by decide) (by decide) (by simp [Box]) (along (by omega))
    (by decide +kernel) (by decide +kernel) ?_ ?_ <;> simp

theorem stepEdge {x : ℤ} (hx : x ≤ -9 ∨ x = -3) :
    defend sheets 3 (-1,3) (-3,-3) (x,-2) := by
  have fly : flies sheets 3 (-1,3) (-3,-3) endBad = true := by decide +kernel
  have ok (p P : Pt) (line : DefenseLine (x,-2) p) (_ : Pass (-3,-3) (x,-2) p)
      (like : LikeQ p P) (bad : endBad P = true) :
      Escape (defend sheets) (3+1) (-1,3) (-3,-3) p := by
    simp only [endBad,Bool.or_eq_true,beq_iff_eq] at bad
    rcases bad with (e|e)|e <;> have := same_mark like e (by simp [Box]) <;>
      subst p <;> simp [DefenseLine] at line <;> omega
  rcases hx with h|rfl
  · exact shortPath (hs:=[]) (by decide) (by decide) (by simp [Box])
      (below (by omega)) (by decide +kernel) fly (by simp) ok
  · exact shortPath (hs:=[]) (by decide) (by decide) (by simp [Box])
      (likeSelf _) (by decide +kernel) fly (by simp) ok

theorem stepLean {x : ℤ} (hx : x ≤ -9 ∨ x = -3) :
    defend sheets 3 (1,1) (-1,-3) (x,-1) := by
  have fly : flies sheets 3 (1,1) (-1,-3) (fun _ => false) = true := by decide +kernel
  rcases hx with h|rfl
  · exact shortPath (hs:=[]) (by decide) (by decide) (by simp [Box])
      (along (by omega)) (by decide +kernel) fly (by simp) (by simp)
  · exact shortPath (hs:=[]) (by decide) (by decide) (by simp [Box])
      (likeSelf _) (by decide +kernel) fly (by simp) (by simp)

theorem stepSlope {x : ℤ} (hx : x ≤ -9 ∨ x = -3) :
    defend sheets 3 (0,1) (-2,-3) (x,-1) := by
  have fly : flies sheets 3 (0,1) (-2,-3) (fun _ => false) = true := by decide +kernel
  rcases hx with h|rfl
  · exact shortPath (hs:=[]) (by decide) (by decide) (by simp [Box])
      (along (by omega)) (by decide +kernel) fly (by simp) (by simp)
  · exact shortPath (hs:=[]) (by decide) (by decide) (by simp [Box])
      (likeSelf _) (by decide +kernel) fly (by simp) (by simp)

theorem stepBase {x : ℤ} (hx : x ≤ -9 ∨ x = -3) :
    defend sheets 3 (1,0) (-1,-4) (x,-1) := by
  have fly : flies sheets 3 (1,0) (-1,-4) (fun _ => false) = true := by decide +kernel
  rcases hx with h|rfl
  · exact shortPath (hs:=[]) (by decide) (by decide) (by simp [Box])
      (along (by omega)) (by decide +kernel) fly (by simp) (by simp)
  · exact shortPath (hs:=[]) (by decide) (by decide) (by simp [Box])
      (likeSelf _) (by decide +kernel) fly (by simp) (by simp)

#print axioms stepOver
#print axioms stepUp
#print axioms stepEdge
end KQKLab.Crest
