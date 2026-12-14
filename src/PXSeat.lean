import MWBits

/-! A three-queen-move entrance. V and Q are relative to C=(s,s);
p is relative to the current black king. c is the parity of the next
possible king crossing, not the parity of the total number of plies. -/
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile
namespace KQKLab.Launch

abbrev flip (x : Pt) : Pt := (x.2,x.1)

def berth (z : ℕ) (c : ℤ) (V : Pt) : Bool :=
  if z = 0 then V == (1,1) || (c == 0 && V == (0,2)) || (c == 1 && V == (0,1))
  else if z = 1 then decide (0 ≤ V.1 ∧ 0 ≤ V.2 ∧ V.1 ≤ 2 ∧ V.2 ≤ 2 ∧
    1 ≤ sm V ∧ sm V ≤ 3)
  else decide (1 ≤ sm V ∧ sm V ≤ (z:ℤ)+1 ∧ V.1 ≤ (z:ℤ) ∧ V.2 ≤ (z:ℤ)) ||
    (z == 2 && (V == (3,0) || V == (0,3)))

def wing (c : ℤ) (V p : Pt) : Bool :=
  V == (1,0) ||
  (V == (2,0) && (if c = 0 then p == (-2,-1) else p != (-1,2))) ||
  (V == (2,1) && c == 0 && (p == (-1,-3) || (!small 4 p && !ray p (0,-1))))

def one (c : ℤ) (V p : Pt) : Bool :=
  (V == (1,1) && p != (2,-1) && p != (-1,2)) ||
  wing c V p || wing c (flip V) (flip p)

def farWing (V p : Pt) : Bool := V == (3,0) && (p == (-3,1) || p == (-2,-1))
def extra (V p : Pt) : Bool := farWing V p || farWing (flip V) (flip p)

def regular (z : ℕ) (V p : Pt) : Bool :=
  decide (1 ≤ sm V ∧ sm V ≤ (z:ℤ)+1 ∧ V.1 ≤ (z:ℤ) ∧ V.2 ≤ (z:ℤ) ∧
    (V.1 = 1-(z:ℤ) → p.1 ≠ 1) ∧ (V.2 = 1-(z:ℤ) → p.2 ≠ 1))

/-- Used for z=1,2,3. At z=3 both seats already meet the previous theorem
with only two charged queen moves. -/
def seat (z : ℕ) (c : ℤ) (V Q : Pt) : Bool :=
  let p := sub Q V
  berth z c V && !ray Q V &&
  (if z = 1 then one c V p else (regular z V p || (z == 2 && extra V p)))

def Next (z : ℕ) (c : ℤ) (V Q : Pt) : Prop :=
  (KAdj V Q ∧ 1 ≤ sm Q) ∨
  ∃ u v, KAdj V u ∧ KAdj u v ∧ seat (z+1) c u Q = true ∧ seat (z+1) (1-c) v Q = true

def Routes : Prop :=
  ∀ (z : ℕ) (c : ℤ) (V Q : Pt), z ≤ 2 → 0 ≤ c → c ≤ 1 →
    berth z c V = true → Q ≠ V → (z=0 → ¬Box 6 Q ∨ sm Q = -1) → Next z c V Q

/-- At z=2, only the two outriders still need the new chart. -/
def ticket (z : ℕ) (c : ℤ) (V p : Pt) : Bool :=
  if z = 0 then !small 4 p && ((c == 0 && V == (1,1)) || (c == 1 && V == (0,1)))
  else if z = 1 then one c V p else extra V p

def Entry (G : Policy) : Prop :=
  ∀ (z : ℕ) (a : ℤ) (U V p : Pt), z ≤ 2 → 0 ≤ a → U.1 ≤ a → U.2 ≤ a →
    -1 ≤ sm U → sm U ≤ 0 → Far (sub U V) O → ¬DefenseLine p O → sub U V ≠ p →
    ticket z (a%2) V p = true →
    (a+z=0 → p.1 ≤ -7 ∧ 5 ≤ p.2 ∧ sm p = -3) →
    Escape G (a+z+2) (plus U V) (sub U V) p

def Ready (G : Policy) : Prop :=
  (∀ h X w q, G h X w q → Box h X) ∧ Entry G ∧
  (∀ h X w q u p, G h X w q → Act w q u p →
    Escape G (h+1) (plus X (sub u w)) u p)

end KQKLab.Launch
