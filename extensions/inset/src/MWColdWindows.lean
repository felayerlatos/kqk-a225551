import MWColdSpec

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt sm Seats block)
namespace KQKLab.Cold
set_option maxHeartbeats 700000

local macro "seat" : tactic =>
  `(tactic| (simp [Up,Down,sm,KAdj,abs_le,Prod.ext_iff] <;> omega))

theorem upWindow (q : Pt) (ne : q ≠ (0,0)) :
    (KAdj (0,0) q ∧ 0 ≤ sm q) ∨ Seats (0,0) q (Up q) := by
  by_contra bad
  obtain ⟨na,no⟩ := not_or.mp bad
  have a := block no (-1,1) (-1,2) (by seat)
  have b := block no (-1,1) (0,0) (by seat)
  have c := block no (0,1) (0,0) (by seat)
  have d := block no (0,1) (1,0) (by seat)
  have e := block no (0,1) (1,1) (by seat)
  have f : q.2 ≠ 0 → DefenseLine q (1,-1) ∨ DefenseLine q (0,0) :=
    fun h => block no (1,-1) (0,0) (by seat)
  have g : q.2 ≠ 0 → DefenseLine q (1,-1) ∨ DefenseLine q (1,0) :=
    fun h => block no (1,-1) (1,0) (by seat)
  have i := block no (1,0) (0,0) (by seat)
  have j := block no (1,1) (0,2) (by seat)
  clear bad no
  simp [KAdj,abs_le,Prod.ext_iff,sm] at ne na
  by_cases hit : DefenseLine q (0,0)
  · clear b c f i
    simp [DefenseLine] at hit a d e g j
    rcases hit with h|h|h|h <;> omega
  · have x := b.resolve_right hit
    have y := c.resolve_right hit
    have z := i.resolve_right hit
    clear a b c d e g i j
    simp [DefenseLine] at hit x y z f
    omega

theorem downWindow (q : Pt) (ne : q ≠ (0,0)) :
    (KAdj (0,0) q ∧ -1 ≤ sm q) ∨ Seats (0,0) q (Down q) := by
  by_contra bad
  obtain ⟨na,no⟩ := not_or.mp bad
  have a : q.1 ≠ -1 → DefenseLine q (-1,1) ∨ DefenseLine q (-2,1) :=
    fun h => block no (-1,1) (-2,1) (by seat)
  have b := block no (0,1) (0,0) (by seat)
  have c := block no (0,1) (1,0) (by seat)
  have d : q.2 ≠ -1 → DefenseLine q (1,-1) ∨ DefenseLine q (1,-2) :=
    fun h => block no (1,-1) (1,-2) (by seat)
  have e := block no (1,0) (0,0) (by seat)
  clear bad no
  simp [KAdj,abs_le,Prod.ext_iff,sm] at ne na
  by_cases hit : DefenseLine q (0,0)
  · clear b e
    simp [DefenseLine] at hit a c d
    rcases hit with h|h|h|h <;> omega
  · have x := b.resolve_right hit
    have y := e.resolve_right hit
    clear b c e
    simp [DefenseLine] at hit x y a d
    rcases x with h|h|h|h <;> omega

#print axioms upWindow
#print axioms downWindow
end KQKLab.Cold
