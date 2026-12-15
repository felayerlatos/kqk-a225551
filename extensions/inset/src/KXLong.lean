import JXFrame
open OMA.S_oeis_a225551
open KCentral (Pt Far)
open KQKLab.Local
namespace KQKLab.Push

theorem restore_line {n : ℕ} {w q b : Pt} (hn : 18≤n) (st : Start n w q b)
    (pos : 2*b.1=(n:ℤ) ∧ 2*b.2=(n:ℤ)-2) (wk : sub w b=(-2,-1))
    (tail : crop (sub q b)=(-2,-6)) :
    ∃ p, WMove n w q b w p ∧ (crop (sub p b)=(5,1) ∨ crop (sub p b)=(6,1)) := by
  have oq := st.2.1
  unfold OnBoard at oq
  simp [crop,sat,Prod.ext_iff] at wk tail
  refine ⟨(b.1+(b.2-q.2)-1,b.2+1),.inr ⟨rfl,?_,?_,?_,?_⟩,?_⟩
  · simp [OnBoard];omega
  · simp [Prod.ext_iff];omega
  · simp [Prod.ext_iff]
  · refine ⟨(1,1),by decide,(b.2-q.2+1).toNat,by omega,?_,?_⟩
    · simp;omega
    · intro i hi lt
      simp [Prod.ext_iff];omega
  · simp [crop,sat];omega

def Sloped (p : Pt) : Prop :=
  (4≤p.1 ∧ p.2=p.1-1) ∨ (p.1≤ -4 ∧ p.2=p.1+1)

private theorem straight {n : ℕ} {w q b p : Pt} (bd : OnBoard n p)
    (axis : (p.1=q.1 ∧ q.1≠w.1 ∧ q.1≠b.1 ∧ p.2≠q.2) ∨
      (p.2=q.2 ∧ q.2≠w.2 ∧ q.2≠b.2 ∧ p.1≠q.1)) : WMove n w q b w p := by
  refine .inr ⟨rfl,bd,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,?_⟩
  rcases axis with a|a
  · by_cases h : q.2<p.2
    · refine ⟨(0,1),by decide,(p.2-q.2).toNat,by omega,?_,?_⟩
      all_goals first | (intro i hi lt;simp [Prod.ext_iff];omega) | (ext <;> simp <;> omega)
    · refine ⟨(0,-1),by decide,(q.2-p.2).toNat,by omega,?_,?_⟩
      all_goals first | (intro i hi lt;simp [Prod.ext_iff];omega) | (ext <;> simp <;> omega)
  · by_cases h : q.1<p.1
    · refine ⟨(1,0),by decide,(p.1-q.1).toNat,by omega,?_,?_⟩
      all_goals first | (intro i hi lt;simp [Prod.ext_iff];omega) | (ext <;> simp <;> omega)
    · refine ⟨(-1,0),by decide,(q.1-p.1).toNat,by omega,?_,?_⟩
      all_goals first | (intro i hi lt;simp [Prod.ext_iff];omega) | (ext <;> simp <;> omega)

theorem restore_skew {n : ℕ} {w q b : Pt} (hn : 18≤n) (st : Start n w q b)
    (pos : 2*b.1=(n:ℤ)+2 ∧ 2*b.2=(n:ℤ)+2) (wk : sub w b=(-2,-2))
    (tail : 5≤|q.1-b.1| ∧ 5≤|q.2-b.2|) :
    ∃ p, WMove n w q b w p ∧ (Sloped (sub p b) ∨ Sloped (sub p b).swap) := by
  have oq := st.2.1
  unfold OnBoard at oq
  simp [Prod.ext_iff] at wk
  simp only [abs_eq_max_neg] at tail
  by_cases a : b.1<q.1
  · by_cases c : q.2=q.1-1
    · refine ⟨(q.2-1,q.2),straight ?_ (.inr ?_),.inr ?_⟩
      all_goals (simp [OnBoard,Sloped];omega)
    · refine ⟨(q.1,q.1-1),straight ?_ (.inl ?_),.inl ?_⟩
      all_goals (simp [OnBoard,Sloped];omega)
  · by_cases c : q.2=q.1+1
    · refine ⟨(q.2+1,q.2),straight ?_ (.inr ?_),.inr ?_⟩
      all_goals (simp [OnBoard,Sloped];omega)
    · refine ⟨(q.1,q.1+1),straight ?_ (.inl ?_),.inl ?_⟩
      all_goals (simp [OnBoard,Sloped];omega)

#print axioms restore_line
#print axioms restore_skew
end KQKLab.Push
