import GXSeat

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest
set_option maxHeartbeats 1200000

theorem bay_box {z : ℕ} {c : ℤ} {V : Pt} (b : bay z c V = true) : Box 3 V ∧ 0 ≤ sm V := by
  unfold bay at b
  split at b
  · simp [O,Prod.ext_iff] at b; simp [Box,sm];omega
  split at b
  · have := of_decide_eq_true b
    unfold Box;omega
  split at b
  · simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,Prod.ext_iff] at b
    simp [Box,sm];omega
  · have := of_decide_eq_true b
    unfold Box;omega

theorem third_clean {c : ℤ} {V Q : Pt} (p : park 3 c V Q = true) : Clean 3 V (sub Q V) := by
  simp only [park,Bool.and_eq_true] at p
  have bay3 := p.1.1
  have last : third V Q = true := p.2
  simp only [bay,show (3:ℕ) ≠ 0 by decide,show (3:ℕ) ≠ 1 by decide,
    show (3:ℕ) ≠ 2 by decide,if_false,decide_eq_true_eq] at bay3
  unfold sm at bay3
  have cond := of_decide_eq_true last
  simp [sm,Prod.ext_iff] at cond
  simp [Clean,Ridge.Regular,sm,Prod.ext_iff,sub];omega

/-- The two special narrow seats are constructed separately on the actual board. -/
def dry (z : ℕ) (c : ℤ) (V Q : Pt) : Bool :=
  bay z c V && !ray Q V &&
  (if z=1 then (!small 6 Q || sm Q == -1) && normal c V Q
   else if z=2 then second V Q else third V Q)

private theorem remoteOne {Q R : Pt} (far : Remote Q R) : sm Q=1 ↔ sm R=1 := by
  have a := far.2.2.1 (0,1) (by simp [Box])
  have b := far.2.2.1 (1,0) (by simp [Box])
  have f := far.1
  have g := far.2.1
  simp [DefenseLine,Box,sm] at a b f g ⊢;omega

private theorem normalRemote {Q R : Pt} (far : Remote Q R) (c : ℤ) (V : Pt) :
    normal c V R = true → normal c V Q = true := by
  have a := far.2.2.2 0 (by decide) (by decide)
  have b := far.2.2.2 1 (by decide) (by decide)
  have t := remoteOne far
  have f := far.1
  have g := far.2.1
  have x : ¬Box 6 Q := by unfold Box at f ⊢;omega
  have y : ¬Box 6 R := by unfold Box at g ⊢;omega
  have l : R ≠ (-1,0) := by simp [Box,Prod.ext_iff] at g ⊢;omega
  have r : Launch.flip R ≠ (-1,0) := by simp [Box,Prod.ext_iff,Launch.flip] at g ⊢;omega
  have s (v : Pt) : sm (Launch.flip v) = sm v := by simp [sm];omega
  have lq : Q ≠ (-1,0) := by simp [Box,Prod.ext_iff] at f ⊢;omega
  have rq : Launch.flip Q ≠ (-1,0) := by simp [Box,Prod.ext_iff,Launch.flip] at f ⊢;omega
  by_cases zero : c=0 <;>
    simp [normal,firstSide,zero,away x,away y,s,l,r,lq,rq,a.1,a.2,b.1,b.2,t]

theorem dryPark {z : ℕ} {c : ℤ} {V Q R : Pt} (rep : Q=R ∨ Remote Q R)
    (start : z=1 → ¬Box 6 Q ∨ sm Q = -1) (h : dry z c V R = true) :
    park z c V Q = true := by
  simp only [dry,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,ray_ok] at h
  simp only [park,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,ray_ok]
  refine ⟨⟨h.1.1,?_⟩,?_⟩
  · rcases rep with rfl|far
    · exact h.1.2
    · exact fun hit => h.1.2 ((far.2.2.1 _ (bay_box h.1.1).1).mp hit)
  have cond := h.2
  by_cases first : z=1
  · simp only [if_pos first,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
      ←Bool.not_eq_true,small_ok,beq_iff_eq] at cond ⊢
    refine ⟨start first,.inl ?_⟩
    rcases rep with rfl|far
    · exact cond.2
    · exact normalRemote far c V cond.2
  simp only [if_neg first] at cond ⊢
  rcases rep with rfl|far
  · exact cond
  have f := far.1
  have g := far.2.1
  have a := far.2.2.2 0 (by decide) (by decide)
  split at cond <;> rename_i hz
  · rw [if_pos hz]
    simp only [second,secondSide,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
      decide_eq_true_eq,Prod.ext_iff] at cond ⊢
    simp [Box] at g
    omega
  · rw [if_neg hz]
    have old := of_decide_eq_true cond
    apply decide_eq_true
    simp [Prod.ext_iff,Box] at f old ⊢;omega

#print axioms bay_box
#print axioms third_clean
end KQKLab.Crest
