import RXColdSpec
import MWColdWindows

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt sm Far depth placed nextStart black Seats)
open KQKLab.Cold (Up Down upWindow downWindow)
open KQKLab.Local KQKLab.Play KQKLab.Launch
namespace KQKLab.Ridge
set_option maxHeartbeats 700000

def Shift (n s z : ℕ) (w Q b : Pt) : Prop :=
  (KAdj b Q ∧ Far w Q) ∨
    Seats b Q (fun v => OnBoard n v ∧ Regular (z+1) (rel s v) (sub Q v))

private theorem upRoute {n s z : ℕ} {w q b Q : Pt} (_big : 8 ≤ s ∧ 2*s ≤ n ∧ n ≤ 2*s+1)
    (hz : 3 ≤ z) (cold : sm w ≤ 2*(s:ℤ)-3) (h : Valid n s z q b) (inner : depth n 1 b)
    (diff : Q ≠ b) (sum : sm b ≤ 2*(s:ℤ)+2) (ord : b.2 ≤ b.1) :
    Shift n s z w Q b := by
  have nz : ((Q.1-b.1,Q.2-b.2) : Pt) ≠ (0,0) := by
    simp [Prod.ext_iff] at diff ⊢; omega
  rcases upWindow _ nz with ⟨adj, bound⟩|m
  · left
    constructor
    · simp [KAdj,abs_le,Prod.ext_iff] at adj ⊢; omega
    · have lo := h.2.1.1
      simp [sm,Far] at cold sum bound lo ⊢; omega
  · right
    refine m.map (fun u => (b.1+u.1,b.2+u.2)) (by simp) ?_ ?_ ?_
    · intro u hu
      have reg := h.2.1
      simp [Up,sm,Prod.ext_iff] at hu
      simp [depth] at inner
      simp [Regular,sm] at reg
      simp [sm] at sum
      simp [Regular,OnBoard,sm]; omega
    · intro u v a
      simp [KAdj,abs_le,Prod.ext_iff] at a ⊢; omega
    · intro u clear
      simp [DefenseLine] at clear ⊢; omega

private theorem flipRoute {n s z : ℕ} {w q b Q : Pt} (_big : 8 ≤ s ∧ 2*s ≤ n ∧ n ≤ 2*s+1)
    (hz : 3 ≤ z) (cold : sm w ≤ 2*(s:ℤ)-3) (h : Valid n s z q b) (inner : depth n 1 b)
    (diff : Q ≠ b) (sum : sm b ≤ 2*(s:ℤ)+2) (ord : b.1 ≤ b.2) :
    Shift n s z w Q b := by
  have nz : ((Q.2-b.2,Q.1-b.1) : Pt) ≠ (0,0) := by
    simp [Prod.ext_iff] at diff ⊢; omega
  rcases upWindow _ nz with ⟨adj, bound⟩|m
  · left
    constructor
    · simp [KAdj,abs_le,Prod.ext_iff] at adj ⊢; omega
    · have lo := h.2.1.1
      simp [sm,Far] at cold sum bound lo ⊢; omega
  · right
    refine m.map (fun u => (b.1+u.2,b.2+u.1)) (by simp) ?_ ?_ ?_
    · intro u hu
      have reg := h.2.1
      simp [Up,sm,Prod.ext_iff] at hu
      simp [depth] at inner
      simp [Regular,sm] at reg
      simp [sm] at sum
      simp [Regular,OnBoard,sm]; omega
    · intro u v a
      simp [KAdj,abs_le,Prod.ext_iff] at a ⊢; omega
    · intro u clear
      simp [DefenseLine] at clear ⊢; omega

private theorem downRoute {n s z : ℕ} {w q b Q : Pt} (_big : 8 ≤ s ∧ 2*s ≤ n ∧ n ≤ 2*s+1)
    (_hz : 3 ≤ z) (cold : sm w ≤ 2*(s:ℤ)-3) (h : Valid n s z q b) (inner : depth n 1 b)
    (diff : Q ≠ b) (sum : 2*(s:ℤ)+3 ≤ sm b) :
    Shift n s z w Q b := by
  have nz : ((Q.1-b.1,Q.2-b.2) : Pt) ≠ (0,0) := by
    simp [Prod.ext_iff] at diff ⊢; omega
  rcases downWindow _ nz with ⟨adj, bound⟩|m
  · left
    constructor
    · simp [KAdj,abs_le,Prod.ext_iff] at adj ⊢; omega
    · have lo := h.2.1.1
      simp [sm,Far] at cold sum bound lo ⊢; omega
  · right
    refine m.map (fun u => (b.1+u.1,b.2+u.2)) (by simp) ?_ ?_ ?_
    · intro u hu
      have reg := h.2.1
      simp [Down,sm,Prod.ext_iff] at hu
      simp [depth] at inner
      simp [Regular,sm] at reg
      simp [sm] at sum
      simp [Regular,OnBoard,sm]; omega
    · intro u v a
      simp [KAdj,abs_le,Prod.ext_iff] at a ⊢; omega
    · intro u clear
      simp [DefenseLine] at clear ⊢; omega

theorem lateRoute {n s z : ℕ} {w q b Q : Pt} (big : 8 ≤ s ∧ 2*s ≤ n ∧ n ≤ 2*s+1) (hz : 3 ≤ z) (cold : sm w ≤ 2*(s:ℤ)-3)
    (h : Valid n s z q b) (inner : KCentral.depth n 1 b) (diff : Q ≠ b) :
    Shift n s z w Q b := by
  by_cases sum : sm b ≤ 2*(s:ℤ)+2
  · by_cases ord : b.2 ≤ b.1
    · exact upRoute big hz cold h inner diff sum ord
    · exact flipRoute big hz cold h inner diff sum (by omega)
  · exact downRoute big hz cold h inner diff (by omega)

#print axioms lateRoute
end KQKLab.Ridge



