import MWFinite

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open OMA.S_oeis_a225551.OddFinisher
open private copyWins meter40 from MWFinite
namespace KQKLab.Board

theorem launchCore {n s : ℕ} (hn : 9 ≤ n) (size : 2*s ≤ n ∧ n ≤ 2*s+1)
    (q : ℤ × ℤ) (start : Start n (0,0) q ((s:ℤ)+1,(s:ℤ)+1))
    (mv : WMove n (0,0) q ((s:ℤ)+1,(s:ℤ)+1) (0,0) ((s:ℤ),(s:ℤ)-1)) :
    ∃ k, Win n k (0,0) q ((s:ℤ)+1,(s:ℤ)+1) := by
  have inside := start.2.2.1
  have board : 9 ≤ n ∧ 2*(s:ℤ) ≤ (n:ℤ) ∧ (n:ℤ) ≤ 2*(s:ℤ)+1 := by omega
  have eq : (s:ℤ)-1+2 = (s:ℤ)+1 := by omega
  have win := copyWins board (by omega) (3*(s:ℤ)-5).toNat (u:=s) (v:=(s:ℤ)-1)
    (by simp [OnBoard] at inside; simp [Copy40,rim40]; omega) (by unfold meter40 rim40; omega)
    (by rw [eq]; exact mv)
  rw [eq] at win
  exact ⟨_,win⟩

theorem launchWin {n s : ℕ} (hn : 9 ≤ n) (size : 2*s ≤ n ∧ n ≤ 2*s+1) :
    Start n (0,0) (0,2*(s:ℤ)-1) ((s:ℤ)+1,(s:ℤ)+1) ∧
    ∃ k, Win n k (0,0) (0,2*(s:ℤ)-1) ((s:ℤ)+1,(s:ℤ)+1) := by
  have st : Start n (0,0) (0,2*(s:ℤ)-1) ((s:ℤ)+1,(s:ℤ)+1) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,centre_not_attacked ?_⟩ <;>
      simp [OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine] <;> omega
  refine ⟨st,launchCore hn size _ st (.inr ⟨rfl,?_,?_,?_,(1,-1),by decide,s,by omega,?_,?_⟩)⟩
  · simp [OnBoard]; omega
  · simp [Prod.ext_iff]; omega
  · simp [Prod.ext_iff]
  · simp [Prod.ext_iff]; omega
  · intro j lo hi stop
    simp [Prod.ext_iff] at stop
    omega

#print axioms launchCore
#print axioms launchWin
end KQKLab.Board

