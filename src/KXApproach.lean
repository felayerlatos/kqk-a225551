import KBase
open OMA.S_oeis_a225551
open KCentral (Pt)
namespace KQKLab.Push

theorem approach_step {n : ℕ} {L e d : ℤ} {w q b : Pt}
    (hn : 18≤n) (ln : (n:ℤ)-1=2*L+e) (be : 0≤e ∧ e≤1) (pos : 1≤d)
    (st : Start n w q b) (left : L-d≤w.1 ∧ w.1≤L ∧ L-d≤w.2 ∧ w.2≤L)
    (eq : w.1=L-d ∨ w.2=L-d) :
    (∃ u, OnBoard n u ∧ KAdj w u ∧ u≠q ∧ L-d+1≤u.1 ∧ u.1≤L+e+d-1 ∧
      L-d+1≤u.2 ∧ u.2≤L+e+d-1) ∨
    (w=(L-d,L-d) ∧ q=(L-d+1,L-d+1)) ∨
    (d=1 ∧ e=0 ∧ q=(L,L) ∧ (w=(L-1,L) ∨ w=(L,L-1))) := by
  have ow := st.1
  unfold OnBoard at ow
  by_cases corner : w.1=L-d ∧ w.2=L-d
  · by_cases blocked : q=(L-d+1,L-d+1)
    · exact .inr (.inl ⟨by ext <;> simp <;> omega,blocked⟩)
    exact .inl ⟨(L-d+1,L-d+1),by simp [OnBoard,KAdj,abs_le,Prod.ext_iff] at blocked ⊢;omega⟩
  by_cases last : d=1 ∧ e=0
  · by_cases blocked : q=(L,L)
    · right;right
      refine ⟨last.1,last.2,blocked,?_⟩
      simp [Prod.ext_iff];omega
    exact .inl ⟨(L,L),by simp [OnBoard,KAdj,abs_le,Prod.ext_iff] at blocked ⊢;omega⟩
  left
  rcases eq with ex|ey
  · by_cases blocked : q=(w.1+1,w.2)
    · exact ⟨(w.1+1,w.2+1),by simp [OnBoard,KAdj,abs_le,Prod.ext_iff,blocked];omega⟩
    exact ⟨(w.1+1,w.2),by simp [OnBoard,KAdj,abs_le,Prod.ext_iff] at blocked ⊢;omega⟩
  · by_cases blocked : q=(w.1,w.2+1)
    · exact ⟨(w.1+1,w.2+1),by simp [OnBoard,KAdj,abs_le,Prod.ext_iff,blocked];omega⟩
    exact ⟨(w.1,w.2+1),by simp [OnBoard,KAdj,abs_le,Prod.ext_iff] at blocked ⊢;omega⟩

#print axioms approach_step
end KQKLab.Push
