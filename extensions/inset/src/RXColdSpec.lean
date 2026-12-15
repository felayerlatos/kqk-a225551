import PXBridgeGeo

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Ridge

def Regular (z : ℕ) (V p : Pt) : Prop :=
  0 ≤ sm V ∧ sm V ≤ (z:ℤ)+1 ∧ 2-(z:ℤ) ≤ V.1 ∧ V.1 ≤ (z:ℤ) ∧
  2-(z:ℤ) ≤ V.2 ∧ V.2 ≤ (z:ℤ) ∧
  ((sm V = 0 ∨ 4 ≤ z) → V.1 = 2-(z:ℤ) → p.1 ≠ 1) ∧
  ((sm V = 0 ∨ 4 ≤ z) → V.2 = 2-(z:ℤ) → p.2 ≠ 1)

def Closed (G : Policy) : Prop :=
  (∀ h X w q, G h X w q → Box h X) ∧
  (∀ h X w q u p, G h X w q → Act w q u p →
    Escape G (h+1) (plus X (sub u w)) u p)

def Late (G : Policy) : Prop :=
  ∀ (z : ℕ) (a : ℤ) (U V p : Pt), 3 ≤ z → -1 ≤ a → U.1 ≤ a → U.2 ≤ a →
    -2 ≤ sm U → sm U ≤ -1 → Far (sub U V) O → ¬DefenseLine p O → sub U V ≠ p →
    Regular z V p → Escape G (a+z+1) (plus U V) (sub U V) p

def Valid (n s z : ℕ) (q b : Pt) : Prop :=
  OnBoard n b ∧ Regular z (rel s b) (sub q b) ∧ ¬DefenseLine q b

def Rest (n s z : ℕ) (q b : Pt) : Prop :=
  Valid n s z q b ∧ ∃ v, KAdj b v ∧ Valid n s z q v

end KQKLab.Ridge
