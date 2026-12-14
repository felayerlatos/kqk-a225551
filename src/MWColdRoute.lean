import MWColdWindows
import MWBridgeSpec

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt sm Seats Far depth block)
namespace KQKLab.Cold
set_option maxHeartbeats 600000

private theorem upRoute {n s z : ℕ} {w q b Q : Pt} (_big : 9 ≤ n ∧ 2*s ≤ n ∧ n ≤ 2*s+1)
    (cold : InCold s w) (h : Safe n s z q b) (inner : depth n 1 b)
    (diff : Q ≠ b) (sum : 2*(s:ℤ)+1 = sm b) (ord : b.2 ≤ b.1) :
    Route n s z w Q b := by
  have nz : ((Q.1-b.1,Q.2-b.2) : Pt) ≠ (0,0) := by
    simp [Prod.ext_iff] at diff ⊢; omega
  rcases upWindow _ nz with ⟨adj, bound⟩|m
  · left
    constructor
    · simp [KAdj,abs_le,Prod.ext_iff] at adj ⊢; omega
    · simp [InCold,sm,Far] at cold sum bound ⊢; omega
  · right
    refine m.map (fun u => (b.1+u.1,b.2+u.2)) (by simp) ?_ ?_ ?_
    · intro u hu
      obtain ⟨_,lo,hi,hx,hy,_,_,init⟩ := h
      simp [Up,sm,Prod.ext_iff] at hu
      simp [depth] at inner
      simp [sm] at sum lo hi
      simp [Safe,OnBoard,sm]; omega
    · intro u v a
      simp [KAdj,abs_le,Prod.ext_iff] at a ⊢; omega
    · intro u clear
      simp [DefenseLine] at clear ⊢; omega

private theorem flipRoute {n s z : ℕ} {w q b Q : Pt} (_big : 9 ≤ n ∧ 2*s ≤ n ∧ n ≤ 2*s+1)
    (cold : InCold s w) (h : Safe n s z q b) (inner : depth n 1 b)
    (diff : Q ≠ b) (sum : 2*(s:ℤ)+1 = sm b) (ord : b.1 ≤ b.2) :
    Route n s z w Q b := by
  have nz : ((Q.2-b.2,Q.1-b.1) : Pt) ≠ (0,0) := by
    simp [Prod.ext_iff] at diff ⊢; omega
  rcases upWindow _ nz with ⟨adj, bound⟩|m
  · left
    constructor
    · simp [KAdj,abs_le,Prod.ext_iff] at adj ⊢; omega
    · simp [InCold,sm,Far] at cold sum bound ⊢; omega
  · right
    refine m.map (fun u => (b.1+u.2,b.2+u.1)) (by simp) ?_ ?_ ?_
    · intro u hu
      obtain ⟨_,lo,hi,hx,hy,_,_,init⟩ := h
      simp [Up,sm,Prod.ext_iff] at hu
      simp [depth] at inner
      simp [sm] at sum lo hi
      simp [Safe,OnBoard,sm]; omega
    · intro u v a
      simp [KAdj,abs_le,Prod.ext_iff] at a ⊢; omega
    · intro u clear
      simp [DefenseLine] at clear ⊢; omega

private theorem downRoute {n s z : ℕ} {w q b Q : Pt} (_big : 9 ≤ n ∧ 2*s ≤ n ∧ n ≤ 2*s+1)
    (cold : InCold s w) (h : Safe n s z q b) (inner : depth n 1 b)
    (diff : Q ≠ b) (sum : 2*(s:ℤ)+2 ≤ sm b) :
    Route n s z w Q b := by
  have nz : ((Q.1-b.1,Q.2-b.2) : Pt) ≠ (0,0) := by
    simp [Prod.ext_iff] at diff ⊢; omega
  rcases downWindow _ nz with ⟨adj, bound⟩|m
  · left
    constructor
    · simp [KAdj,abs_le,Prod.ext_iff] at adj ⊢; omega
    · simp [InCold,sm,Far] at cold sum bound ⊢; omega
  · right
    refine m.map (fun u => (b.1+u.1,b.2+u.2)) (by simp) ?_ ?_ ?_
    · intro u hu
      obtain ⟨_,lo,hi,hx,hy,_,_,init⟩ := h
      simp [Down,sm,Prod.ext_iff] at hu
      simp [depth] at inner
      simp [sm] at sum lo hi
      simp [Safe,OnBoard,sm]; omega
    · intro u v a
      simp [KAdj,abs_le,Prod.ext_iff] at a ⊢; omega
    · intro u clear
      simp [DefenseLine] at clear ⊢; omega

theorem coldRoute {n s z : ℕ} {w q b Q : Pt} (big : 9 ≤ n ∧ 2*s ≤ n ∧ n ≤ 2*s+1) (cold : InCold s w)
    (h : Safe n s z q b) (inner : KCentral.depth n 1 b) (diff : Q ≠ b) :
    Route n s z w Q b := by
  by_cases sum : 2*(s:ℤ)+1 = sm b
  · by_cases ord : b.2 ≤ b.1
    · exact upRoute big cold h inner diff sum ord
    · exact flipRoute big cold h inner diff sum (by omega)
  · have lo := h.2.1
    exact downRoute big cold h inner diff (by omega)

#print axioms coldRoute
end KQKLab.Cold

