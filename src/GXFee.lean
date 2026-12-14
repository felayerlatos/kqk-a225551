import GXSeat
import GXPay
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-- Admission predicates use the post-white queen relative to the black
king. The only first-move state not checked at height three is (0,2);
that branch enters a short, explicitly certified detour instead. -/
def sideFee (c : ℤ) (V p : Pt) : Bool :=
  (V == (1,0) && p != (-1,2)) ||
  (V == (2,0) && c == 1 && p != (-2,1) && p.1 != -1) ||
  (V == (2,1) && c == 0 && (p == (-3,-1) ||
      (!small 4 p && ray p (-1,-1) && p.1 != -1 && p.2 != -1)))

def fee (z : ℕ) (c : ℤ) (V p : Pt) : Bool :=
  if z = 0 then !small 4 p && ((c == 0 && V == (1,1)) || (c == 1 && V == (0,1)))
  else if z = 1 then
     (V == (1,1) && (c == 1 || small 4 p || (p.1 != -1 && p.2 != -1))) ||
     sideFee c V p || sideFee c (flip V) (flip p) ||
     (V == (0,2) && c == 0 && (p == (-2,-1) || (!small 4 p && p.2 == -1))) ||
     (V == (1,2) && c == 1 && p != (2,-1))
  else second V (plus V p)

def PassToSheet (M : Pack) : Prop :=
  ∀ {z : ℕ} {a : ℤ} {U V p P : Pt}, z ≤ 2 → 3 ≤ a+z+2 →
    U.1 ≤ a → U.2 ≤ a → -2 ≤ sm U → sm U ≤ -1 →
    Far (sub U V) O → ¬DefenseLine p O → sub U V ≠ p →
    Box 3 V → LikeQ p P → P ∈ queens → fee z (a%2) V P = true →
    (z=1 → V=(0,2) → 4 ≤ a+z+2 ∨ a%2=1) →
    Escape (defend M) (a+z+2) (plus U V) (sub U V) p

end KQKLab.Crest
