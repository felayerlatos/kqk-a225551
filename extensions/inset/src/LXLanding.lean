import LXCore
import LXLandData
import LXPauseData
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
open KCentral (depth)

theorem largeH {n k : ℕ} {L e h y : ℤ} {w q b : Pt}
    (hn : 18≤n) (ln : (n:ℤ)-1=2*L+e) (be : 0≤e ∧ e≤1)
    (st : Start n w q b) (box : Box 2 (sub w b)) (row : L-1≤y ∧ y≤L)
    (ch : Chain h (sub w (L,y)) (sub q (L,y)) (sub b (L,y)))
    (large : 5≤h) (pay : (n:ℤ)-1-2-h≤k) : Win n k w q b := by
  have ahead : Ahead n (L+h-1) w b := by
    have x : Trail h (w.1-L) (b.1-L) ∨ Trail (h-1) (w.1-L) (b.1-L) :=
      ch.2.imp_right And.left
    have g := ch.1
    simp only [Ahead,Trail] at x g ⊢;omega
  exact aiming hn st box ahead (by unfold price;omega)

theorem seat2 {n k : ℕ} {L e d j : ℤ} {b : Pt} (hn : 18≤n)
    (ln : (n:ℤ)-1=2*L+e) (be : 0≤e ∧ e≤1)
    (st : Start n (L-d,L-d) (L+j,L+j) b) (pos : 1≤d) (chair : j=e ∨ j=e+2)
    (box : Box 2 (sub (L-d,L-d) b)) (pay : (n:ℤ)-1+(d-2)≤k) :
    Win n k (L-d,L-d) (L+j,L+j) b := by
  by_cases big : 4≤d
  · simp only [Box] at box
    exact broad hn st box .l (by omega) (by simp [dist];omega)
  have dd : d∈[1,2,3] := by simp only [List.mem_cons,List.not_mem_nil,or_false];omega
  have jj : j∈chairs e := by simpa [chairs] using chair
  have cells := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp seats e (mem_flags be)) d dd) j jj
  have ok := List.all_eq_true.mp cells _ (mem_ring st box)
  exact chosen hn ln st (by simp) (by simp) box
    (by simp only [Box,locate] at box ⊢;omega) (by omega) pay ok

theorem pause_win {n k : ℕ} {L e h fee : ℤ} {w q b : Pt}
    (hn : 18≤n) (ln : (n:ℤ)-1=2*L+e) (be : 0≤e ∧ e≤1)
    (st : Start n w q b) (box : Box 2 (sub w b))
    (range : 0≤h ∧ h≤4) (few : 0≤fee ∧ fee≤1)
    (x : Trail (h-1) (w.1-L) (b.1-L)) (y : Trail h (w.2-L) (b.2-L))
    (pass : Passed (sub w (L,L)) (sub q (L,L)) (sub b (L,L)))
    (pay : (n:ℤ)-1+(-1-fee-h)≤k) (data : onPause e h fee (sub q (L,L))=true) :
    Win n k w q b := by
  have ok := landing (o:=(L,L)) data st box (by omega) (by omega) x y
  have valid : fence (sub w (L,L)) (sub q (L,L)) (sub (sub w (L,L)) (sub w b))=true := by
    simp only [Passed,fence,decide_eq_true_eq] at pass ⊢;omega
  rw [valid,Bool.not_true,Bool.false_or] at ok
  exact chosen hn ln st rfl rfl box
    (by simp only [Box,locate,Trail] at x y box ⊢;omega)
    (by unfold spanH;split <;> omega) pay ok

theorem central {n k : ℕ} {L e : ℤ} {q b : Pt}
    (hn : 18≤n) (ln : (n:ℤ)-1=2*L+e) (be : 0≤e ∧ e≤1)
    (st : Start n (L,L) q b) (pay : (n:ℤ)-1-1≤k) :
    Win n k (L,L) q b := by
  apply pursuit (p:=8) hn st (by simp [depth];omega) (by omega)
  intro i h w v ge cost s box hist
  by_cases big : 5≤h
  · exact largeH hn ln be s box (by omega) hist big (by omega)
  have short : 0≤h ∧ h≤4 := by omega
  obtain ⟨y,x|⟨x,slope,band,pass⟩⟩ := hist
  · by_cases now : h=0
    · apply center2 hn ln be s _ box (by omega)
      simp only [Trail,Prod.ext_iff] at x y ⊢;omega
    have t := List.all_eq_true.mp (List.all_eq_true.mp loose _ (mem_flags be)) h (ht_mem short)
    rw [ordinary,if_neg now] at t
    have ok := landing (o:=(L,L)) t s box (by omega) (by omega) x y
    rw [compact_eq] at ok
    exact redeem hn s (located ln rfl) (by simp only [locate,Trail,Box] at x y box ⊢;omega)
      (by omega) (by omega) (by unfold Box at *;omega) rfl
      (insideQ (by unfold Box at *;omega)) ok
  have t := List.all_eq_true.mp (List.all_eq_true.mp caught _ (mem_flags be)) h (ht_mem short)
  apply pause_win (fee:=0) hn ln be s box short (by decide) x y pass (by omega)
  have mm : q.2-L∈values h := by
    simp only [abs_le] at band
    exact value_mem band.1 band.2 (by omega)
  obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp t _ mm)
  have eq : sub q (L,L)=(q.2-L,q.2-L) ∨ sub q (L,L)=(-(q.2-L),q.2-L) := by
    change |q.1-L|=|q.2-L| at slope
    simp only [Prod.ext_iff,and_true]
    clear *- slope
    simp only [abs_eq_max_neg] at slope;omega
  rcases eq with e|e
  · rw [e];exact a
  rw [e];exact c

#print axioms seat2
#print axioms central
end KQKLab.Push
