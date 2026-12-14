-- Read-only extraction from Proof/OMAStatements/S_oeis_a225551.lean and Proof/L39Scope.lean.
-- Original chess problem credited to Sudharsan Rajendiran. SolRules supplies identical chess rules.
-- No odd-only diameter theorem is needed for the new proof.
import WGeom
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Fin

namespace OMA.S_oeis_a225551

noncomputable def a (n : ℕ) : ℕ :=
  sSup {k | ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} k}

namespace OddWitness
private abbrev Coord39 (n : ℕ) := Fin n × Fin n
private def liftCoord39 {n : ℕ} (p : Coord39 n) : (ℤ × ℤ) := (p.1.val,p.2.val)

private theorem encode39 {n : ℕ} {p : (ℤ × ℤ)} (on : OnBoard n p) :
    ∃ u : Coord39 n, liftCoord39 u=p := by
  obtain ⟨x,y⟩ := p
  unfold OnBoard at on
  dsimp at on
  exact ⟨(⟨x.toNat,by omega⟩,⟨y.toNat,by omega⟩),by simp [liftCoord39,Prod.ext_iff];omega⟩

private noncomputable def least39 (n : ℕ) (w q b : (ℤ × ℤ)) : ℕ := by
  classical
  exact if h : ∃ k, Win n k w q b then Nat.find h else 0

private theorem isLeast39 {n : ℕ} {w q b : (ℤ × ℤ)} (h : ∃ k, Win n k w q b) :
    IsLeast {k | Win n k w q b} (least39 n w q b) := by
  classical
  rw [least39,dif_pos h]
  exact ⟨Nat.find_spec h,fun _ m => Nat.find_min' h m⟩

private def depths39 (n : ℕ) : Set ℕ :=
  {k | ∃ w q b, Start n w q b ∧ IsLeast {j | Win n j w q b} k}

private theorem boundDepth39 (n : ℕ) : BddAbove (depths39 n) := by
  classical
  let cost : Coord39 n × Coord39 n × Coord39 n → ℕ :=
    fun t => least39 n (liftCoord39 t.1) (liftCoord39 t.2.1) (liftCoord39 t.2.2)
  apply (Set.finite_range cost).bddAbove.mono
  rintro k ⟨w,q,b,st,least⟩
  obtain ⟨i,hi⟩ := encode39 st.1
  obtain ⟨j,hj⟩ := encode39 st.2.1
  obtain ⟨l,hl⟩ := encode39 st.2.2.1
  refine ⟨(i,j,l),?_⟩
  change least39 n (liftCoord39 i) (liftCoord39 j) (liftCoord39 l)=k
  rw [hi,hj,hl]
  exact (isLeast39 ⟨k,least.1⟩).unique least

#print a
#print axioms boundDepth39
end OddWitness
end OMA.S_oeis_a225551
