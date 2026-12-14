import JXGame
import JXMirror
import KXLong
import JXInside

open OMA.S_oeis_a225551
open KCentral (Pt Far depth)
open KQKLab.Local
namespace KQKLab.Push

def Skew (q : Pt) : Prop := q.1-q.2=1 ∧ (4≤q.1 ∨ q.1≤ -3)

theorem skew_start {n : ℕ} {w q b : Pt} (hn : 18≤n) (st : Start n w q b)
    (pos : 2*b.1=(n:ℤ)+2 ∧ 2*b.2=(n:ℤ)+2) (wk : sub w b=(-2,-2))
    (tail : 5≤|q.1-b.1| ∧ 5≤|q.2-b.2|) :
    ∃ p, WMove n w q b w p ∧ (Skew (sub p b) ∨ Skew (sub p b).swap) := by
  obtain ⟨p,m,h⟩ := restore_skew hn st pos wk tail
  refine ⟨p,m,?_⟩
  simp [Skew,Sloped] at h ⊢
  omega

private theorem diagonal {q p : Pt} {block : Pt → Prop}
    (fromQ : q.1-q.2=1) (toP : p.1-p.2=1) (ne : p≠q)
    (free : ∀ x : Pt, x.1-x.2=1 → ¬block x) : Reach block q p := by
  simp [Prod.ext_iff] at ne
  by_cases h : q.1<p.1
  · refine ⟨(1,1),by decide,(p.1-q.1).toNat,by omega,?_,?_⟩
    · ext <;> simp <;> omega
    · intro i _ _
      exact free _ (by dsimp;omega)
  · refine ⟨(-1,-1),by decide,(q.1-p.1).toNat,by omega,?_,?_⟩
    · ext <;> simp <;> omega
    · intro i _ _
      exact free _ (by dsimp;omega)

theorem off_skew {n : ℕ} {w q b a : Pt} (st : Start n w q b)
    (diag : a.1=a.2) (wk : w.1=w.2) (sl : Skew (sub q a)) : b.1-b.2≠1 := by
  intro h
  apply st.2.2.2.2.2.2.2
  simp only [Skew] at sl
  refine diagonal (by omega) h (Ne.symm st.2.2.2.2.1) ?_
  rintro x hx rfl;omega

theorem along_skew {n : ℕ} {w q b a : Pt} {i : ℤ} (hn : 18≤n)
    (st : Start n w q b) (pos : 2*a.1=(n:ℤ)+2 ∧ 2*a.2=(n:ℤ)+2)
    (wk : w.1=w.2) (sl : Skew (sub q a)) (t : -2≤i ∧ i≤3) :
    WMove n w q b w (a.1+i,a.2+i-1) := by
  have off := off_skew (a:=a) st (by omega) wk sl
  simp only [Skew] at sl
  refine .inr ⟨rfl,?_,?_,?_,?_⟩
  · simp [OnBoard];omega
  · simp [Prod.ext_iff];omega
  · simp [Prod.ext_iff];omega
  · refine diagonal (by omega) (by dsimp;omega) (by simp [Prod.ext_iff];omega) ?_
    rintro x hx (rfl|rfl) <;> omega

theorem safe_interior {n k : ℕ} {w q b u p : Pt} (hn : 18≤n) (st : Start n w q b)
    (room : depth n 1 b) (mv : WMove n w q b u p) (f : Far p b)
    (next : ∀ v, KAdj b v → Start n u p v → Win n k u p v) : Win n (k+1) w q b := by
  obtain ⟨ou,op,_,ne,wide⟩ := KCentral.placed st mv
  refine ⟨u,p,mv,interior_live (by omega) ou op st.2.2.1 wide ne room,?_⟩
  intro v m
  have nc : v≠p := by
    intro e
    subst v
    have a := m.2.1
    simp [KAdj,abs_le] at a
    unfold Far at f
    omega
  exact ⟨nc,next v m.2.1 (KCentral.nextStart st mv m nc)⟩

#print axioms skew_start
#print axioms off_skew
#print axioms along_skew
#print axioms safe_interior
end KQKLab.Push
