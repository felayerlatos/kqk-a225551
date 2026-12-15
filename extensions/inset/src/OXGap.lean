import OXLayers
import A225551
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Matrix
namespace KQKLab.Inner

/-! Two white king squares of the same depth need not have the same
maximum. A single finite example suffices to distinguish the quantifiers. -/
set_option maxHeartbeats 2000000

def fixedMask (n : ℕ) (w : Pt) := block n <<< (top n * (idx n w).toNat)
def fixedTimes (n : ℕ) (w : Pt) : Set ℕ :=
  {k | ∃ q b, Start n w q b ∧ IsLeast {i | Win n i w q b} k}

theorem fixedUpper {n k : ℕ} (small : n≤17) {w : Pt}
    (test : diff (start n &&& fixedMask n w) (won n k) = 0) :
    ∀ q b, Start n w q b → Win n k w q b := by
  intro q b st
  have on : Inside n w q b := ⟨st.1,st.2.1,st.2.2.1⟩
  have cover : cell n (fixedMask n w) w q b := by
    refine bit_lift.mpr (bit_spread.mpr ⟨b,on.2.2,
      bit_spread.mpr ⟨q,on.2.1,bit_unit.mpr ?_⟩⟩)
    rw [Nat.cast_mul,Int.toNat_of_nonneg (idx_nonneg st.1)]
    unfold pos;omega
  apply ((exactly small k on).mp _).2
  by_contra bad
  have z := bit_diff.mpr ⟨bit_and.mpr ⟨(start_ok small on).mpr st,cover⟩,bad⟩
  rw [test] at z;exact bit_empty z

theorem different : IsGreatest (fixedTimes 9 (0,0)) 11 ∧
    IsGreatest (fixedTimes 9 (2,0)) 10 := by
  have upper : ∀ q b, Start 9 (2,0) q b → Win 9 10 (2,0) q b :=
    fixedUpper (by decide) (by decide +kernel)
  have st : Start 9 (2,0) (8,0) (3,4) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,centre_not_attacked ?_⟩ <;>
      simp [OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine]
  have early : (won 9 9).testBit (pos 9 (2,0) (8,0) (3,4)).toNat=false := by decide +kernel
  have on : Inside 9 (2,0) (8,0) (3,4) := ⟨st.1,st.2.1,st.2.2.1⟩
  have old := KQKLab.Result.sharp 9 (by decide)
  refine ⟨⟨⟨_,_,old⟩,?_⟩,⟨⟨_,_,st,upper _ _ st,?_⟩,?_⟩⟩
  · rintro i ⟨q,b,a,m⟩
    exact m.2 (KQKLab.Result.allStarts 9 (by decide) _ q b a)
  · intro i hit
    by_contra short
    have v : Win 9 9 (2,0) (8,0) (3,4) :=
      KnightRun.liftBudget (show Win 9 i (2,0) (8,0) (3,4) from hit) (by omega)
    have x := ((exactly (by decide) 9 on).mpr ⟨st,v⟩).2
    rw [early] at x;contradiction
  · rintro i ⟨q,b,a,m⟩
    exact m.2 (upper q b a)

#print axioms fixedUpper
#print axioms different
end KQKLab.Inner
