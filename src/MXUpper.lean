import MXStart
import LXLanding
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

/-! Spending a preparatory queen move costs one tempo. The two available
seats restrict that queen, and a sideways entry when it occupies the
center is charged only on the vertical axis. -/
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
open KCentral (depth)

theorem savings {n : ℕ} {L e : ℤ} (hn : 18≤n) (ln : (n:ℤ)-1=2*L+e)
    (be : 0≤e ∧ e≤1) : Boon n L e := by
  intro k j b chair st pay
  have jj : j∈chairs e := by simpa [chairs] using chair
  let y := L-(if j=0 then 1 else 0)
  have row : L-1≤y ∧ y≤L := by unfold y;split <;> omega
  have start : depth n 8 (L,y) := by
    simp only [depth,Nat.cast_ofNat]
    unfold y;split <;> omega
  apply pursuit hn st start (by omega)
  intro i h w v ge cost s box hist
  by_cases big : 5≤h
  · exact largeH hn ln be s box row hist big (by omega)
  have short : 0≤h ∧ h≤4 := by omega
  change Chain h (sub w (L,y)) (sub (L+j,L+j) (L,y)) (sub v (L,y)) at hist
  obtain ⟨hy,hx|⟨hx,slope,band,pass⟩⟩ := hist
  · have t := List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp fixed _ (mem_flags be)) _ (ht_mem short)) _ jj
    have ok := landing (o:=(L,y)) t s box (by omega) (by omega) hx hy
    have atW : sub w (L,L) = plus (sub w (L,y)) (stool j) := by
      simp only [Prod.ext_iff,stool,y,plus];omega
    have bound : Box 19 (locate e (plus (sub w (L,y)) (stool j)) (sub w v)) := by
      rw [← atW]
      simp only [Box,locate,Trail] at box hx hy ⊢;omega
    exact chosen hn ln s atW (by simp) box bound
      (by unfold spanH;split <;> omega) (by omega) ok
  have nz : j≠0 := by
    intro eq
    simp [y,eq] at slope
    exact (by decide : (0:ℤ)≠|1|) slope
  have yy : y=L := by simp [y,nz]
  rw [yy] at hx hy band pass
  have close : j≤h := by
    simp only [abs_le] at band;omega
  have t := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp expected _ (mem_flags be)) _ (ht_mem short)) _ jj
  rw [decide_eq_false (by omega : ¬(j=0 ∨ h<j)),Bool.false_or] at t
  exact pause_win (k:=i) (fee:=1) (h:=h) hn ln be s box short (by decide) hx hy pass (by omega)
    (by simpa [sub] using t)

/-- The winning strategy is valid for every legal start, with no
prior assumption that the position can be won at all. -/
theorem force {n : ℕ} (hn : 18≤n) (w q b : Pt) (st : Start n w q b) :
    Win n (2*n-3-n/2) w q b := by
  let L : ℤ := ((n-1)/2:ℕ)
  let e : ℤ := (n:ℤ)-1-2*L
  have ln : (n:ℤ)-1=2*L+e := by unfold e;omega
  have be : 0≤e ∧ e≤1 := by unfold e L;omega
  have plain : Plain n L := fun _ _ _ s pay => central hn ln be s pay
  have way : OnWay n L e := fun _ _ _ _ _ s pos left eq box pay =>
    approach2 hn ln be s pos left eq box pay
  have seat : OnSeat n L e := fun _ _ _ _ s pos choice box pay =>
    seat2 hn ln be s pos choice box pay
  exact assembly hn ln be plain (savings hn ln be) way seat w q b st

#print axioms savings
#print axioms force
end KQKLab.Push
