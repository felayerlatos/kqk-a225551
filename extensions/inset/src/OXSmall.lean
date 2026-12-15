import HXSlice
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Matrix
namespace KQKLab.Inner

set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

def valueAt (n : ℕ) : ℕ :=
  if n≤2 then 0 else if n=3 then 1 else if n=4 then 4 else
  if n=5 then 6 else if n=6 then 7 else if n=7 then 8 else if n=8 then 10 else
  2*n-3-n/2

theorem noStart {n : ℕ} (small : n≤2) (w q b : Pt) : ¬Start n w q b := by
  intro st
  have f := KCentral.farStart st
  have ow := st.1
  have ob := st.2.2.1
  simp only [OnBoard,Far] at ow ob f
  omega

theorem emptyValue {n : ℕ} (small : n≤2) : a n=0 := by
  unfold a
  have none : {k | ∃ w q b, Start n w q b ∧ IsLeast {i | Win n i w q b} k} = ∅ := by
    ext k
    simp [noStart small]
  rw [none]
  simp

def Tiny (n : ℕ) : Prop :=
  a n=valueAt n ∧ ∀ w q b, Start n w q b → Win n (valueAt n) w q b

theorem board3 : Tiny 3 := by
  have st : Start 3 (0,0) (0,1) (2,0) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,centre_not_attacked ?_⟩ <;>
      simp [OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine]
  have sol := exactFrom (k:=0) (by decide) (by decide +kernel) st (by decide +kernel)
  exact ⟨sol.1,sol.2.1⟩

theorem board4 : Tiny 4 := by
  have st : Start 4 (0,0) (1,1) (3,0) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,centre_not_attacked ?_⟩ <;>
      simp [OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine]
  have sol := exactFrom (k:=3) (by decide) (by decide +kernel) st (by decide +kernel)
  exact ⟨sol.1,sol.2.1⟩

theorem board5 : Tiny 5 := by
  have st : Start 5 (0,0) (1,0) (2,2) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,centre_not_attacked ?_⟩ <;>
      simp [OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine]
  have sol := exactFrom (k:=5) (by decide) (by decide +kernel) st (by decide +kernel)
  exact ⟨sol.1,sol.2.1⟩

theorem board6 : Tiny 6 := by
  have st : Start 6 (0,0) (1,1) (4,3) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,centre_not_attacked ?_⟩ <;>
      simp [OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine]
  have sol := exactFrom (k:=6) (by decide) (by decide +kernel) st (by decide +kernel)
  exact ⟨sol.1,sol.2.1⟩

theorem board7 : Tiny 7 := by
  have st : Start 7 (0,0) (2,0) (3,3) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,centre_not_attacked ?_⟩ <;>
      simp [OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine]
  have sol := exactFrom (k:=7) (by decide) (by decide +kernel) st (by decide +kernel)
  exact ⟨sol.1,sol.2.1⟩

theorem board8 : Tiny 8 := by
  have st : Start 8 (0,0) (1,1) (5,4) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,centre_not_attacked ?_⟩ <;>
      simp [OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine]
  have sol := exactFrom (k:=9) (by decide) (by decide +kernel) st (by decide +kernel)
  exact ⟨sol.1,sol.2.1⟩

theorem tiny {n : ℕ} (small : n≤8) : Tiny n := by
  by_cases low : n≤2
  · have e : valueAt n=0 := by simp [valueAt,low]
    exact ⟨(emptyValue low).trans e.symm,fun w q b s=>(noStart low w q b s).elim⟩
  rcases (show n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl
  · exact board3
  · exact board4
  · exact board5
  · exact board6
  · exact board7
  · exact board8

#print axioms tiny
end KQKLab.Inner
