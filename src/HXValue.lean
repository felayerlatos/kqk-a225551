import HXWin
import WValue
open OMA.S_oeis_a225551
open KCentral (Pt Far)
namespace KQKLab.Matrix

set_option maxHeartbeats 900000

theorem upper {n k : ℕ} (small : n ≤ 17) (ok : won n k = start n) :
    ∀ w q b, Start n w q b → Win n k w q b := by
  intro w q b st
  have on : Inside n w q b := ⟨st.1,st.2.1,st.2.2.1⟩
  apply ((exactly small k on).mp _).2
  rw [ok];exact (start_ok small on).mpr st

theorem value {n k : ℕ} {w q b : Pt}
    (all : ∀ W Q B, Start n W Q B → Win n (k+1) W Q B)
    (st : Start n w q b) (prev : ¬Win n k w q b) : a n = k+1 := by
  have endpt : IsGreatest {i | ∃ W Q B, Start n W Q B ∧ IsLeast {j | Win n j W Q B} i} (k+1) := by
    constructor
    · refine ⟨w,q,b,st,all w q b st,?_⟩
      intro j win
      by_contra bad
      exact prev (KnightRun.liftBudget (show Win n j w q b from win) (by omega))
    · rintro i ⟨W,Q,B,h,minimal⟩
      exact minimal.2 (all W Q B h)
  exact endpt.csSup_eq

theorem exactFrom {n k : ℕ} {w q b : Pt} (small : n ≤ 17)
    (full : won n (k+1)=start n) (st : Start n w q b)
    (absent : (won n k).testBit (pos n w q b).toNat = false) :
    a n = k+1 ∧ (∀ W Q B, Start n W Q B → Win n (k+1) W Q B) ∧ ¬Win n k w q b := by
  have on : Inside n w q b := ⟨st.1,st.2.1,st.2.2.1⟩
  have prior : ¬Win n k w q b := by
    intro win
    have paid := ((exactly small k on).mpr ⟨st,win⟩).2
    rw [absent] at paid;contradiction
  exact ⟨value (upper small full) st prior,upper small full,prior⟩

theorem original {n : ℕ} (lo : 9 ≤ n) : Start n (0,0) (1,0) (middle n) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,Shared.centre_not_attacked ?_⟩ <;>
    simp [middle,OnBoard,KAdj,abs_le,Prod.ext_iff,Shared.DefenseLine] <;> omega

theorem finite {n k : ℕ} (lo : 9 ≤ n) (hi : n ≤ 17) (checked : test n k = true) :
    a n = k+1 ∧ (∀ W Q B, Start n W Q B → Win n (k+1) W Q B) ∧
      ¬Win n k (0,0) (1,0) (middle n) := by
  simp only [test,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at checked
  exact exactFrom hi checked.1 (original lo) checked.2

#print axioms value
#print axioms finite
end KQKLab.Matrix
