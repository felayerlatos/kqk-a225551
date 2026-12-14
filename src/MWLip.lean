import KWindows

/-! Geometry of the last two files, with no parity or board-size approximation.
The only unbounded variable in the little lip below is the queen. -/
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Seats block strip stripEscape black Far)
namespace KQKLab
set_option maxHeartbeats 450000

def Lip (p : Pt) : Prop := -1 ≤ p.1 ∧ p.1 ≤ 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2

theorem lipCover (q : Pt) (ne : q ≠ (0,0)) :
    KAdj (0,0) q ∨ Seats (0,0) q Lip ∨
    q = (-2,1) ∨ q = (-1,2) ∨ q = (0,2) := by
  by_contra bad
  have no : ¬Seats (0,0) q Lip := fun h => bad (.inr (.inl h))
  have p1 := block no (-1,0) (-1,1) (by simp [Lip,KAdj,abs_le,Prod.ext_iff])
  have p2 := block no (-1,0) (0,0) (by simp [Lip,KAdj,abs_le,Prod.ext_iff])
  have p3 := block no (-1,0) (0,1) (by simp [Lip,KAdj,abs_le,Prod.ext_iff])
  have p4 := block no (-1,1) (0,0) (by simp [Lip,KAdj,abs_le,Prod.ext_iff])
  have p5 := block no (0,1) (-1,2) (by simp [Lip,KAdj,abs_le,Prod.ext_iff])
  have p6 := block no (0,1) (0,0) (by simp [Lip,KAdj,abs_le,Prod.ext_iff])
  have p7 := block no (0,1) (0,2) (by simp [Lip,KAdj,abs_le,Prod.ext_iff])
  simp only [not_or] at bad
  have na : ¬KAdj (0,0) q := bad.1
  have e := bad.2.2
  clear bad no
  simp [KAdj,abs_le,Prod.ext_iff] at ne na e
  by_cases hit : DefenseLine q (0,0)
  · clear p2 p4 p6
    simp [DefenseLine] at hit p1 p3 p5 p7
    rcases hit with h|h|h|h <;> omega
  · have f := p2.resolve_right hit
    have g := p4.resolve_right hit
    have i := p6.resolve_right hit
    clear p1 p2 p3 p4 p5 p6 p7
    simp [DefenseLine] at hit f g i
    omega


#print axioms lipCover
end KQKLab
