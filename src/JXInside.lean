import KBase

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far black)
namespace KQKLab.Push
set_option maxHeartbeats 600000

/-- Covering the three other cells in any incident 2×2 square without
offering a capture forces the queen to one of its two knight offsets. -/
private theorem quadrant {n : ℕ} {w q b : Pt}
    (ob : OnBoard n b) (ne : q ≠ b)
    (pin : ∀ v, OnBoard n v → KAdj b v → Far w v → v ≠ q ∧ DefenseLine q v)
    {x y : ℤ} (hx : (x=1 ∨ x= -1) ∧ 0 ≤ b.1+x ∧ b.1+x < n)
    (hy : (y=1 ∨ y= -1) ∧ 0 ≤ b.2+y ∧ b.2+y < n)
    (sep : (w.1+2 ≤ b.1 ∧ x=1) ∨ (b.1+2 ≤ w.1 ∧ x= -1) ∨
      (w.2+2 ≤ b.2 ∧ y=1) ∨ (b.2+2 ≤ w.2 ∧ y= -1)) :
    (q.1=b.1+x ∧ q.2=b.2+2*y) ∨ (q.1=b.1+2*x ∧ q.2=b.2+y) := by
  unfold OnBoard at ob
  have h := pin (b.1+x,b.2) (by simp [OnBoard];omega)
    (by simp [KAdj,abs_le,Prod.ext_iff];omega) (by simp [Far];omega)
  have v := pin (b.1,b.2+y) (by simp [OnBoard];omega)
    (by simp [KAdj,abs_le,Prod.ext_iff];omega) (by simp [Far];omega)
  have d := pin (b.1+x,b.2+y) (by simp [OnBoard];omega)
    (by simp [KAdj,abs_le,Prod.ext_iff];omega) (by simp [Far];omega)
  simp [Prod.ext_iff,DefenseLine] at ne h v d
  rcases hx.1 with rfl|rfl <;> rcases hy.1 with rfl|rfl <;> omega

set_option linter.unusedVariables false in
theorem interior_live {n : ℕ} {w q b : Pt} (hn : 5 ≤ n) (ow : OnBoard n w)
    (oq : OnBoard n q) (ob : OnBoard n b) (wide : Far w b) (ne : q ≠ b)
    (room : KCentral.depth n 1 b) :
    Attacked w q b ∨ ∃ v, BMove n w q b v := by
  right
  by_contra live
  have pin (v : Pt) (bd : OnBoard n v) (adj : KAdj b v) (f : Far w v) :
      v ≠ q ∧ DefenseLine q v := by
    refine ⟨fun eq => live ⟨v,black bd adj f (.inl eq)⟩,?_⟩
    by_contra no
    exact live ⟨v,black bd adj f (.inr no)⟩
  unfold KCentral.depth at room
  unfold Far at wide
  by_cases dx : w.1+2 ≤ b.1 ∨ b.1+2 ≤ w.1
  · obtain ⟨x,hx⟩ : ∃ x : ℤ, (w.1+2 ≤ b.1 ∧ x=1) ∨ (b.1+2 ≤ w.1 ∧ x= -1) := by
      rcases dx with a|a
      · exact ⟨1,by omega⟩
      · exact ⟨-1,by omega⟩
    have l := quadrant (x:=x) (y:=1) ob ne pin (by omega) (by omega) (by omega)
    have r := quadrant (x:=x) (y:= -1) ob ne pin (by omega) (by omega) (by omega)
    omega
  · obtain ⟨y,hy⟩ : ∃ y : ℤ, (w.2+2 ≤ b.2 ∧ y=1) ∨ (b.2+2 ≤ w.2 ∧ y= -1) := by
      by_cases a : w.2+2 ≤ b.2
      · exact ⟨1,by omega⟩
      · exact ⟨-1,by omega⟩
    have l := quadrant (x:=1) (y:=y) ob ne pin (by omega) (by omega) (by omega)
    have r := quadrant (x:= -1) (y:=y) ob ne pin (by omega) (by omega) (by omega)
    omega

#print axioms interior_live
end KQKLab.Push
