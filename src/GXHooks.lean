import GXRise
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem atSeat {h : ℤ} {U V Q v : Pt} (adj : KAdj V v) (far : Far U v)
    (free : ¬DefenseLine Q v)
    (res : defend sheets h (plus U v) (sub U v) (sub Q v)) :
    Escape (defend sheets) h (plus U V) (sub U V) (sub Q V) := by
  refine ⟨sub v V,?_,?_,.inr ⟨?_,?_⟩⟩
  · simp [KAdj,Prod.ext_iff,abs_le] at adj ⊢;omega
  · simp [Far] at far ⊢;omega
  · simp [DefenseLine] at free ⊢;omega
  convert res using 1 <;> simp [Prod.ext_iff]

theorem reverseCorner {x : ℤ} (hx : x ≤ -8 ∨ x = -2) :
    defend sheets 2 (-1,1) (-1,-3) (x,-1) := by
  have d : x-1 ≤ -9 ∨ x-1 = -3 := by omega
  have fly : flies sheets 2 (-1,1) (-1,-3) (fun _ => false) = true := by decide +kernel
  have a : Escape (defend sheets) 3 (-1,2) (-1,-2) (x,-1) := by
    refine ⟨(1,0),by simp [KAdj,abs_le],by simp [Far],.inr ⟨?_,stepUp d⟩⟩
    simp [DefenseLine];omega
  have b : Escape (defend sheets) 3 (0,2) (0,-2) (x,-1) := by
    refine ⟨(1,0),by simp [KAdj,abs_le],by simp [Far],.inr ⟨?_,stepOver d⟩⟩
    simp [DefenseLine];omega
  rcases hx with h|rfl
  · refine shortPath (hs:=[(-2,-2),(-1,-2),(0,-3),(0,-2)]) (by decide) (by decide)
      (by simp [Box]) (along (by omega)) (by decide +kernel) fly ?_ (by simp)
    intro u mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · refine ⟨(1,1),by simp [KAdj,abs_le],by simp [Far],.inr ⟨?_,stepEdge d⟩⟩
      simp [DefenseLine];omega
    · exact a
    · refine ⟨(-1,0),by simp [KAdj,abs_le],by simp [Far],.inr ⟨?_,?_⟩⟩
      · simp [DefenseLine];omega
      exact stepLeft (x:=x-(-1)) (by omega)
    · exact b
  · refine shortPath (hs:=[(-1,-2),(0,-2)]) (by decide) (by decide)
      (by simp [Box]) (likeSelf _) (by decide +kernel) fly ?_ (by simp)
    intro u mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact a
    · exact b

theorem reverseWide {x y : ℤ} (hx : x ≤ -6) (hy : x+y = -1) :
    defend sheets 2 (-1,1) (-1,-3) (x,y) := by
  refine shortPath (hs:=[(0,-2)]) (bad:=fun _ => false) (by decide) (by decide)
    (by simp [Box]) (facing hx hy) (by decide +kernel) (by decide +kernel) ?_ (by simp)
  intro u mem;simp at mem;subst u
  refine ⟨(1,0),by simp [KAdj,abs_le],by simp [Far],.inr ⟨?_,?_⟩⟩
  · simp [DefenseLine];omega
  exact stepWide (x:=x-1) (y:=y-0) (by omega) (by omega)

theorem cornerTwo {x : ℤ} (hx : x ≤ -8 ∨ x = -2) :
    Escape (defend sheets) 2 (plus (-1,-1) (1,2)) (sub (-1,-1) (1,2)) (sub (x,1) (1,2)) := by
  apply atSeat (v:=(0,2))
  · simp [KAdj,abs_le]
  · simp [Far]
  · simp [DefenseLine];omega
  simpa [plus,sub] using reverseCorner hx

theorem wideTwo {x y : ℤ} (hx : x ≤ -6) (hy : x+y = 1) :
    Escape (defend sheets) 2 (plus (-1,-1) (1,1)) (sub (-1,-1) (1,1)) (sub (x,y) (1,1)) := by
  apply atSeat (v:=(0,2))
  · simp [KAdj,abs_le]
  · simp [Far]
  · simp [DefenseLine];omega
  simpa [plus,sub] using reverseWide (x:=x) (y:=y-2) hx (by omega)

/-- The complete height-three crossing when the black king has not yet
moved off the second rank. -/
theorem cornerThree {x : ℤ} {U : Pt} (hx : x ≤ -8 ∨ x = -2)
    (l : U.1 ≤ 0) (r : U.2 ≤ 0) (lo : -2 ≤ sm U) (hi : sm U ≤ -1) :
    Escape (defend sheets) 3 (plus U (0,2)) (sub U (0,2)) (sub (x,1) (0,2)) := by
  have d : x-1 ≤ -9 ∨ x-1 = -3 := by omega
  rcases (show U=(-2,0) ∨ U=(-1,0) ∨ U=(-1,-1) ∨ U=(0,-1) ∨ U=(0,-2) by
    unfold sm at lo hi;simp [Prod.ext_iff];omega) with rfl|rfl|rfl|rfl|rfl
  · apply atSeat (v:=(1,3))
    · simp [KAdj,abs_le]
    · simp [Far]
    · simp [DefenseLine];omega
    exact stepEdge d
  · apply atSeat (v:=(1,2))
    · simp [KAdj,abs_le]
    · simp [Far]
    · simp [DefenseLine];omega
    exact stepUp d
  · apply atSeat (v:=(1,2))
    · simp [KAdj,abs_le]
    · simp [Far]
    · simp [DefenseLine];omega
    exact stepSlope d
  · apply atSeat (v:=(1,2))
    · simp [KAdj,abs_le]
    · simp [Far]
    · simp [DefenseLine];omega
    exact stepLean d
  · apply atSeat (v:=(1,2))
    · simp [KAdj,abs_le]
    · simp [Far]
    · simp [DefenseLine];omega
    exact stepBase d

#print axioms cornerTwo
#print axioms cornerThree
#print axioms wideTwo
end KQKLab.Crest
