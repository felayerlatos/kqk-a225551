import GXAtlas
import GXCharge
import GXLow
import GXRemote

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest
set_option maxHeartbeats 1200000

private theorem firstPark {c : ℤ} {V Q : Pt} (paid : park 1 c V Q = true) :
    (¬Box 6 Q ∨ sm Q = -1) ∧ (normal c V Q = true ∨ narrow c V Q = true) := by
  simp only [park,if_true,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    ←Bool.not_eq_true,small_ok,beq_iff_eq] at paid
  exact paid.2

theorem visit {z : ℕ} {a : ℤ} {U V Q : Pt} (hz : z=1 ∨ z=2)
    (x : U.1 ≤ a) (y : U.2 ≤ a) (lo : -2 ≤ sm U) (hi : sm U ≤ -1)
    (far : Far (sub U V) O) (ne : sub U V ≠ sub Q V) (paid : park z (a%2) V Q = true) :
    Escape (defend sheets) (a+z+2) (plus U V) (sub U V) (sub Q V) := by
  have ha : -1 ≤ a := by unfold sm at lo;omega
  have fact := paid
  simp only [park,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,ray_ok] at fact
  have clear := fact.1.2
  by_cases short : a+z+2 = 2
  · have e : z=1 := by omega
    have d : a= -1 := by omega
    have eq : U=(-1,-1) := by unfold sm at lo;simp [Prod.ext_iff];omega
    subst z a U
    change park 1 1 V Q = true at paid
    obtain ⟨mask,normal|thin⟩ := firstPark paid
    · exact normalTwo mask clear normal
    · simp only [narrow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at thin
      obtain ⟨⟨rfl,qy⟩,qx⟩ := thin
      have eQ : Q=(Q.1,1) := Prod.ext rfl qy
      rw [eQ]
      exact cornerTwo qx
  by_cases detour : z=1 ∧ V=(0,2) ∧ a=0
  · obtain ⟨rfl,rfl,rfl⟩ := detour
    change park 1 0 (0,2) Q = true at paid
    have thin := (firstPark paid).2.resolve_left (by simp [normal,firstSide,Launch.flip])
    simp only [narrow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at thin
    have eQ : Q=(Q.1,1) := Prod.ext rfl thin.1.2
    rw [eQ]
    exact cornerThree thin.2 x y lo hi
  have free : ¬DefenseLine (sub Q V) O := by simp [DefenseLine] at clear ⊢;omega
  have nz : sub Q V ≠ O := by intro eq;apply free;rw [eq];exact .inl rfl
  obtain ⟨P,mem,like⟩ := queen_rep nz
  have feePaid := charge hz (by omega) (by omega) paid like
  refine toSheet (by omega) (by omega) x y lo hi far free ne (bay_box fact.1.1).1
    like mem feePaid ?_
  intro z1 v
  have nzA : a ≠ 0 := fun eq => detour ⟨z1,v,eq⟩
  omega

#print axioms visit
end KQKLab.Crest
