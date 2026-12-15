import GXLow
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev homeQ (s : ℕ) : Pt := (-(s:ℤ),(s:ℤ)-1)
private theorem axialX {x y : ℤ} (hx : x ≤ -7) (hy : x+y = -2) :
    defend sheets 2 O (-2,0) (x,y) := by
  refine shortPath (hs:=[]) (bad:=fun P => P == (2,0)) (by decide) (by decide)
    (by simp [Box]) (facingTwo hx hy) (by decide +kernel) (by decide +kernel) (by simp) ?_
  intro p P ray _ r e
  have := same_mark r (beq_iff_eq.mp e) (by simp [Box])
  subst p;simp [DefenseLine] at ray;omega

private theorem axialY {x y : ℤ} (hx : x ≤ -7) (hy : x+y = -2) :
    defend sheets 2 O (0,-2) (x,y) := by
  refine shortPath (hs:=[]) (bad:=fun P => P == (0,2)) (by decide) (by decide)
    (by simp [Box]) (facingTwo hx hy) (by decide +kernel) (by decide +kernel) (by simp) ?_
  intro p P ray _ r e
  have := same_mark r (beq_iff_eq.mp e) (by simp [Box])
  subst p;simp [DefenseLine] at ray;omega

private theorem collarX {x y : ℤ} (hx : x ≤ -7) (hy : x+y = -2) :
    defend sheets 2 (-1,0) (-3,0) (x,y) :=
  shortPath (hs:=[]) (bad:=fun _ => false) (by decide) (by decide)
    (by simp [Box]) (facingTwo hx hy) (by decide +kernel) (by decide +kernel) (by simp) (by simp)

private theorem collarY {x y : ℤ} (hx : x ≤ -7) (hy : x+y = -2) :
    defend sheets 2 (0,-1) (0,-3) (x,y) :=
  shortPath (hs:=[]) (bad:=fun _ => false) (by decide) (by decide)
    (by simp [Box]) (facingTwo hx hy) (by decide +kernel) (by decide +kernel) (by simp) (by simp)

theorem firstTwo {s : ℕ} {U : Pt} (hs : 8 ≤ s)
    (l : U.1 ≤ 0) (r : U.2 ≤ 0) (lo : -2 ≤ sm U) (hi : sm U ≤ -1) :
    Escape (defend sheets) 2 (plus U (1,1)) (sub U (1,1)) (sub (homeQ s) (1,1)) := by
  rcases (show U=(-1,-1) ∨ U=(-2,0) ∨ U=(-1,0) ∨ U=(0,-1) ∨ U=(0,-2) by
    unfold sm at lo hi;simp [Prod.ext_iff];omega) with rfl|rfl|rfl|rfl|rfl
  · apply doubleOne
    · right;simp [sm];omega
    · simp [sm];omega
  · apply atSeat (v:=(1,0))
    · simp [KAdj,abs_le]
    · simp [Far]
    · simp [DefenseLine];omega
    exact collarX (by simp;omega) (by simp;omega)
  · apply atSeat (v:=(1,0))
    · simp [KAdj,abs_le]
    · simp [Far]
    · simp [DefenseLine];omega
    exact axialX (by simp;omega) (by simp;omega)
  · apply atSeat (v:=(0,1))
    · simp [KAdj,abs_le]
    · simp [Far]
    · simp [DefenseLine];omega
    exact axialY (by simp;omega) (by simp;omega)
  · apply atSeat (v:=(0,1))
    · simp [KAdj,abs_le]
    · simp [Far]
    · simp [DefenseLine];omega
    exact collarY (by simp;omega) (by simp;omega)

theorem homeLine {n s : ℕ} {Q : Pt} (hs : 8 ≤ s) (on : OnBoard n Q)
    (line : DefenseLine (home s) Q) :
    (¬Box 6 (rel s Q) ∨ sm (rel s Q) = -1) ∧
    ((rel s Q).2=1 → (rel s Q).1 ≤ -8 ∨ (rel s Q).1 = -2) ∧
    (sm (rel s Q)=1 → (rel s Q).1 ≤ -6) := by
  simp [DefenseLine,OnBoard,Box,sm] at on line ⊢;omega

theorem fastResponse {n s : ℕ} {Q : Pt} (hs : 8 ≤ s) (on : OnBoard n Q)
    (line : DefenseLine (home s) Q) :
    Escape (defend sheets) 2 (plus diagonal (1,1)) (sub diagonal (1,1)) (sub (rel s Q) (1,1)) := by
  obtain ⟨b,_,left⟩ := homeLine hs on line
  by_cases eq : sm (rel s Q) = 1
  · exact wideTwo (x:=(rel s Q).1) (y:=(rel s Q).2) (left eq) eq
  exact doubleOne b eq

#print axioms firstTwo
#print axioms fastResponse
end KQKLab.Crest
