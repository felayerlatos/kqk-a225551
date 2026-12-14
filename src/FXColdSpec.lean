import RXColdSpec

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest

def Clean (z : ℕ) (V p : Pt) : Prop :=
  Ridge.Regular z V p ∧
  (V = ((z:ℤ),2-(z:ℤ)) → p ≠ (-1,2)) ∧
  (V = (2-(z:ℤ),(z:ℤ)) → p ≠ (2,-1))

def Valid (n s z : ℕ) (q b : Pt) : Prop :=
  OnBoard n b ∧ Clean z (rel s b) (sub q b) ∧ ¬DefenseLine q b

def Rest (n s z : ℕ) (q b : Pt) : Prop :=
  Valid n s z q b ∧ ∃ v, KAdj b v ∧ Valid n s z q v

end KQKLab.Crest
