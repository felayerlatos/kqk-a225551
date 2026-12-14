import RXColdSpec
import PXMask

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Ridge

/-- Boundary demands after removing the available dilation. -/
def hi (u : Pt) (y : ℤ) : Bool :=
  decide (-2 ≤ y ∧ y ≤ 1 ∧ (y = 1 → u.1 ≤ -4) ∧
    (sm u ≤ -3 ∨ u.1 = -5 ∨ u.2 = -5))

def lo (u p : Pt) (y : ℤ) : Bool :=
  decide (1 ≤ y ∧ y ≤ 3 ∧
    (sm u ≤ -1-y ∨ u.1 = -5 ∨ u.2 = -5) ∧
    (-1-y ≤ sm u ∨ u.1 = 5 ∨ u.2 = 5) ∧
    (0 ≤ u.1 → p.1 ≠ 1))

def Fringe (u p T : Pt) : Prop :=
  Box 2 T ∨
  (T.1 = 3 ∧ hi u T.2 = true) ∨ (T.1 = -3 ∧ lo u p T.2 = true) ∨
  (T.2 = 3 ∧ hi (flip u) T.1 = true) ∨
  (T.2 = -3 ∧ lo (flip u) (flip p) T.1 = true)

def shrink (r : ℤ) (Y : Pt) : Pt := sub Y (snap r Y)
end KQKLab.Ridge
