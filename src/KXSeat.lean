import KBase
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far depth)
namespace KQKLab.Push

theorem choose_seat {n : ℕ} {L e d : ℤ} {b : Pt} (hn : 18≤n)
    (ln : (n:ℤ)-1=2*L+e) (be : 0≤e ∧ e≤1) (_pos : 1≤d) (diff : 2≤d+e)
    (st : Start n (L-d,L-d) (L-d+1,L-d+1) b) :
    ∃ j : ℤ, (j=e ∨ j=e+2) ∧ WMove n (L-d,L-d) (L-d+1,L-d+1) b
      (L-d,L-d) (L+j,L+j) ∧ depth n 3 (L+j,L+j) ∧ Far (L+j,L+j) b := by
  have clear (t : ℤ) (ht : L-d+1 < t) : (t,t) ≠ b := by
    intro eq
    subst b
    apply st.2.2.2.2.2.2.2
    apply centre_attack_leftBelow _ (Ne.symm st.2.2.2.2.1) (.inl (by dsimp;omega))
    simp [DefenseLine]
  obtain ⟨j,hj,far⟩ : ∃ j : ℤ, (j=e ∨ j=e+2) ∧ Far (L+j,L+j) b := by
    by_cases f : Far (L+e,L+e) b
    · exact ⟨e,.inl rfl,f⟩
    refine ⟨e+2,.inr rfl,?_⟩
    by_contra bad
    apply clear (L+e+1) (by omega)
    simp only [Far] at f bad
    ext <;> dsimp <;> omega
  refine ⟨j,hj,.inr ⟨rfl,?_,?_,clear _ (by omega),?_⟩,?_,far⟩
  · simp [OnBoard];omega
  · simp [Prod.ext_iff];omega
  · refine ⟨(1,1),by decide,(d+j-1).toNat,by omega,?_,?_⟩
    · simp;omega
    · intro i hi lt
      simp only [mul_one]
      rintro (h|h)
      · simp [Prod.ext_iff] at h;omega
      · exact clear _ (by omega) h
  · simp [depth];omega

#print axioms choose_seat
end KQKLab.Push
