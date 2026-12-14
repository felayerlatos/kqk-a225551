import FXColdSpec
import FXSpec
import RXLens
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest

/-- At an extreme, the residual central coordinates must point back in
towards the leading king. These are requirements before Black's move. -/
def lead (u : Pt) (y : ℤ) : Bool := decide (
    ¬(u.1 = 0 ∧ (u.2 = -2 ∨ u.2 = 2)) ∧
    u ≠ (-1,2) ∧ (u = (-1,-2) → y ≤ 0))

def lag (u p : Pt) : Bool := decide (
    ((u.1 = 0 ∧ (u.2 = -2 ∨ u.2 = 2)) → p.1 ≠ 1) ∧
    ¬(u.1 = 1 ∧ (u.2 = -2 ∨ u.2 = 2)))

def bend (u p : Pt) : Bool := decide (
    (sm u ≤ -4 ∨ u.1 = -5 ∨ u.2 = -5) ∧
    (-4 ≤ sm u ∨ u.1 = 5 ∨ u.2 = 5) ∧
    p ≠ (-1,2) ∧ (u.2 ≤ 0 ∨ p.2 ≠ 1))

def Rib (u p T : Pt) : Prop :=
   (-1 ≤ T.2 ∧ T.2 ≤ 1 ∧ ((T.1=2 ∧ lead u T.2=true) ∨ (T.1= -2 ∧ lag u p=true))) ∨
   (T = (2,-2) ∧ bend u p=true)

def Demand (u p T : Pt) : Prop :=
  Box 1 T ∨ Rib u p T ∨ Rib (flip u) (flip p) (flip T)

end KQKLab.Crest
