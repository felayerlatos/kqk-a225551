import JXInside
import JXCorner
import JXLive

open OMA.S_oeis_a225551
open KCentral (Pt Far placed nextStart depth)
namespace KQKLab.Push

private theorem pursue {n k : ℕ} {w q b u p : Pt} (st : Start n w q b)
    (mv : WMove n w q b u p) (far : Far p b)
    (live : Attacked u p b ∨ ∃ v, BMove n u p b v)
    (next : ∀ v, BMove n u p b v → Start n u p v → Win n k u p v) :
    Win n (k+1) w q b := by
  refine ⟨u,p,mv,live,?_⟩
  intro v m
  have ne : v≠p := by
    intro eq
    subst v
    have a := m.2.1
    simp [KAdj,abs_le] at a
    unfold Far at far
    omega
  exact ⟨ne,next v m (nextStart st mv m ne)⟩

private theorem queen_far {n : ℕ} {w q b : Pt} (st : Start n w q b) : Far q b := by
  apply KCentral.farOf st.2.2.2.2.1
  intro a
  apply st.2.2.2.2.2.2.2
  refine ⟨(b.1-q.1,b.2-q.2),?_,1,by decide,?_,?_⟩
  · simp [KAdj,abs_le,Prod.ext_iff] at a
    simp [dirs];omega
  · simp
  · intro j h e;omega

theorem march {n k : ℕ} {w q b u : Pt} (hn : 18 ≤ n) (st : Start n w q b)
    (gap : 3 ≤ |w.1-b.1| ∨ 3 ≤ |w.2-b.2|) (bd : OnBoard n u) (adj : KAdj w u)
    (free : u≠q) (pay : |w.1-b.1|+3 ≤ (k:ℤ)+1 ∧ |w.2-b.2|+3 ≤ (k:ℤ)+1)
    (edge : ((|w.1-b.1|≤3 ∧ |w.2-b.2|≤3) ∧ ¬depth n 1 b) → Win n (k+1) w q b)
    (next : ∀ v, BMove n u q b v → Start n u q v → Win n k u q v) :
    Win n (k+1) w q b := by
  have step (r : ℤ) (dist : r+1 ≤ |w.1-b.1| ∨ r+1 ≤ |w.2-b.2|) :
      r ≤ |u.1-b.1| ∨ r ≤ |u.2-b.2| := by
    simp [KAdj,abs_le] at adj
    simp only [abs_eq_max_neg] at dist ⊢
    omega
  have sep := step 2 gap
  simp only [abs_eq_max_neg] at sep
  have wide : Far u b := by unfold Far;omega
  have mv : WMove n w q b u q :=
    .inl ⟨rfl,bd,adj,free,by simp [Prod.ext_iff];omega,by simp [KAdj,abs_le];omega⟩
  by_cases long : 4 ≤ |w.1-b.1| ∨ 4 ≤ |w.2-b.2|
  · rcases far_live (by omega) bd st.2.1 st.2.2.1 (step 3 long) st.2.2.2.2.1 with live|⟨e,kn⟩
    · exact pursue st mv (queen_far st) live next
    exact corner_win (by omega) st long e kn (by omega)
  by_cases room : depth n 1 b
  · exact pursue st mv (queen_far st)
      (interior_live (by omega) bd st.2.1 st.2.2.1 wide st.2.2.2.2.1 room) next
  exact edge ⟨by omega,room⟩

theorem escort {n k : ℕ} {w q b p : Pt} (hn : 18 ≤ n) (st : Start n w q b)
    (gap : 3 ≤ |w.1-b.1| ∨ 3 ≤ |w.2-b.2|) (mv : WMove n w q b w p)
    (inward : depth n 3 p) (far : Far p b)
    (next : ∀ v, BMove n w p b v → Start n w p v → Win n k w p v) :
    Win n (k+1) w q b := by
  obtain ⟨ow,op,_,ne,_⟩ := placed st mv
  apply pursue st mv far _ next
  apply (far_live (by omega) ow op st.2.2.1 gap ne).resolve_right
  rintro ⟨e,kn⟩
  unfold depth at inward
  simp only [abs_eq_max_neg] at kn
  omega

#print axioms march
#print axioms escort
end KQKLab.Push
