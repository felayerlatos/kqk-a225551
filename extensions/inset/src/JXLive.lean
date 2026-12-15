import KBase

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far black)
namespace KQKLab.Push
set_option maxHeartbeats 600000

private theorem step {n : ℕ} {x : ℤ} (hn : 5 ≤ n) (l : 0 ≤ x) (r : x < n) :
    ∃ d : ℤ, (d=1 ∨ d= -1) ∧ 0 ≤ x+d ∧ x+d < n := by
  by_cases last : x+1=n
  · exact ⟨-1,by omega⟩
  · exact ⟨1,by omega⟩

/-- Covering the three other cells in any incident 2×2 square without
offering a capture forces the queen to one of its two knight offsets. -/
private theorem quadrant {n : ℕ} {q b : Pt}
    (ob : OnBoard n b) (ne : q ≠ b)
    (pin : ∀ v, OnBoard n v → KAdj b v → v ≠ q ∧ DefenseLine q v)
    {x y : ℤ} (hx : (x=1 ∨ x= -1) ∧ 0 ≤ b.1+x ∧ b.1+x < n)
    (hy : (y=1 ∨ y= -1) ∧ 0 ≤ b.2+y ∧ b.2+y < n) :
    (q.1=b.1+x ∧ q.2=b.2+2*y) ∨ (q.1=b.1+2*x ∧ q.2=b.2+y) := by
  unfold OnBoard at ob
  have h := pin (b.1+x,b.2) (by simp [OnBoard];omega)
    (by simp [KAdj,abs_le,Prod.ext_iff];omega)
  have v := pin (b.1,b.2+y) (by simp [OnBoard];omega)
    (by simp [KAdj,abs_le,Prod.ext_iff];omega)
  have d := pin (b.1+x,b.2+y) (by simp [OnBoard];omega)
    (by simp [KAdj,abs_le,Prod.ext_iff];omega)
  simp [Prod.ext_iff,DefenseLine] at ne h v d
  rcases hx.1 with rfl|rfl <;> rcases hy.1 with rfl|rfl <;> omega

private theorem unitAbs {a d : ℤ} (sign : d=1 ∨ d= -1) (dist : a=d ∨ a=2*d) :
    (a=d → |a|=1) ∧ (a=2*d → |a|=2) := by
  by_cases pos : 0 ≤ a
  · rw [abs_of_nonneg pos];omega
  · rw [abs_of_nonpos (by omega)];omega

-- The interface keeps both placement hypotheses for callers. In fact
-- the argument needs only the black king's placement and a distance gap.
set_option linter.unusedVariables false in
theorem far_live {n : ℕ} {w q b : Pt} (hn : 5 ≤ n) (ow : OnBoard n w)
    (oq : OnBoard n q) (ob : OnBoard n b)
    (gap : 3 ≤ |w.1-b.1| ∨ 3 ≤ |w.2-b.2|) (ne : q ≠ b) :
    (Attacked w q b ∨ ∃ v, BMove n w q b v) ∨
    (((b.1=0 ∨ b.1+1=n) ∧ (b.2=0 ∨ b.2+1=n)) ∧
      ((|q.1-b.1|=1 ∧ |q.2-b.2|=2) ∨ (|q.1-b.1|=2 ∧ |q.2-b.2|=1))) := by
  by_cases live : ∃ v, BMove n w q b v
  · exact .inl (.inr live)
  right
  have pin (v : Pt) (bd : OnBoard n v) (adj : KAdj b v) : v ≠ q ∧ DefenseLine q v := by
    have f : Far w v := by
      by_contra bad
      simp [Far,KAdj,abs_le] at bad adj
      have x : |w.1-b.1| ≤ 2 := abs_le.mpr (by omega)
      have y : |w.2-b.2| ≤ 2 := abs_le.mpr (by omega)
      omega
    refine ⟨fun eq => live ⟨v,black bd adj f (.inl eq)⟩,?_⟩
    by_contra no
    exact live ⟨v,black bd adj f (.inr no)⟩
  obtain ⟨x,hx⟩ := step hn ob.1 ob.2.1
  obtain ⟨y,hy⟩ := step hn ob.2.2.1 ob.2.2.2
  have pair := quadrant ob ne pin hx hy
  unfold OnBoard at ob
  refine ⟨⟨?_,?_⟩,?_⟩
  · by_contra interior
    have rev := quadrant ob ne pin (x:= -x) (by omega) hy
    omega
  · by_contra interior
    have rev := quadrant ob ne pin hx (y:= -y) (by omega)
    omega
  · have ax := unitAbs (a:=q.1-b.1) hx.1 (by omega)
    have ay := unitAbs (a:=q.2-b.2) hy.1 (by omega)
    omega

example : Attacked (0,0) (1,2) (4,3) ∨ ∃ v, BMove 5 (0,0) (1,2) (4,3) v := by
  apply (far_live (n:=5) (w:=(0,0)) (q:=(1,2)) (b:=(4,3)) (by decide)
    (by unfold OnBoard;decide) (by unfold OnBoard;decide) (by unfold OnBoard;decide)
    (by decide) (by decide)).resolve_right
  decide

#print axioms far_live
end KQKLab.Push
