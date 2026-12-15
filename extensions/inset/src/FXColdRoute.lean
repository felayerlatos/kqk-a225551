import FXColdSpec
import RXColdRoute

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt sm Far depth Seats)
open KQKLab.Local KQKLab.Play KQKLab.Launch
namespace KQKLab.Crest

def Shift (n s z : ℕ) (w Q b : Pt) : Prop :=
  (KAdj b Q ∧ Far w Q) ∨
    Seats b Q (fun v => OnBoard n v ∧ Clean (z+1) (rel s v) (sub Q v))

/-- Both seats lie within two steps. At either forbidden tip the queen
must therefore lie in the northeast unit square of the old king. -/
private theorem cleanSeat {s z : ℕ} {w b q Q v : Pt}
    (cold : sm w ≤ 2*(s:ℤ)-3) (orig : Ridge.Regular z (rel s b) (sub q b))
    (diff : Q ≠ b) (no : ¬(KAdj b Q ∧ Far w Q))
    (steps : b.1-2 ≤ v.1 ∧ v.1 ≤ b.1+2 ∧ b.2-2 ≤ v.2 ∧ v.2 ≤ b.2+2)
    (reg : Ridge.Regular (z+1) (rel s v) (sub Q v)) :
    Clean (z+1) (rel s v) (sub Q v) := by
  have impossible (x : b.1 ≤ Q.1 ∧ Q.1 ≤ b.1+1)
      (y : b.2 ≤ Q.2 ∧ Q.2 ≤ b.2+1) : False := by
    apply no
    refine ⟨⟨diff.symm,?_,?_⟩,?_⟩
    · rw [abs_le];omega
    · rw [abs_le];omega
    · have low := orig.1
      simp [sm,Far] at low cold ⊢;omega
  obtain ⟨_,_,l,x,k,y,_⟩ := orig
  simp only at l x k y
  refine ⟨reg,?_,?_⟩ <;> intro tip offset <;>
    simp [Prod.ext_iff,rel,sub] at tip offset <;> apply impossible <;> omega

theorem lateRoute {n s z : ℕ} {w q b Q : Pt}
    (big : 8 ≤ s ∧ 2*s ≤ n ∧ n ≤ 2*s+1) (hz : 3 ≤ z) (cold : sm w ≤ 2*(s:ℤ)-3)
    (h : Valid n s z q b) (inner : KCentral.depth n 1 b) (diff : Q ≠ b) :
    Shift n s z w Q b := by
  by_cases take : KAdj b Q ∧ Far w Q
  · exact .inl take
  have prev : Ridge.Valid n s z q b := ⟨h.1,h.2.1.1,h.2.2⟩
  obtain ⟨u,v,a,d,hu,hv,fu,fv⟩ := (Ridge.lateRoute big hz cold prev inner diff).resolve_left take
  refine .inr ⟨u,v,a,d,⟨hu.1,?_⟩,⟨hv.1,?_⟩,fu,fv⟩
  · apply cleanSeat cold prev.2.1 diff take _ hu.2
    simp only [KAdj,abs_le] at a;omega
  · apply cleanSeat cold prev.2.1 diff take _ hv.2
    simp only [KAdj,abs_le] at a d;omega

#print axioms lateRoute
end KQKLab.Crest
