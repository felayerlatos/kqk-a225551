import RXBeam
import RXLens
import PXHotAsk
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Ridge


def slide (m : Table) (low : Bool) (u p : Pt) : ℕ :=
  let i := label u
  (m i 49 ||| total sources fun q =>
    if Beam.reaches q p then m i (code q) else 0) &&& window low

def requireCell (m : Deck) (low : Bool) (u p : Pt) :=
  slide (m low) low u p ||| askWalk (m low) low u p

def rim (u p : Pt) (x y : ℤ) : Bool :=
  decide (x = 3) && hi u y || decide (x = -3) && lo u p y

def edge (u p : Pt) (turn : Bool) : ℕ :=
  total [(3,-2),(3,-1),(3,0),(3,1),(-3,1),(-3,2),(-3,3)] fun b =>
    if rim u p b.1 b.2 then mark (if turn then flip b else b) else 0

def middle := enlarge (enlarge (mark O))

def fringeMask (u p : Pt) : ℕ :=
  middle ||| edge u p false ||| edge (flip u) (flip p) true

def center (u : Pt) := sub (-2,-2) u
def centerOK (u p : Pt) :=
  small 2 (center u) &&
    (u != (0,-2) || p.1 != 1) && (u != (-2,0) || p.2 != 1)

def certRow (m : Deck) (u p : Pt) : Bool :=
  if skip u p || capture u p then true else
    let b := offer (m false) false u p
    covers b (requireCell m true u p) &&
      covers (enlarge b) (requireCell m false u p) &&
    (if ray p O then true else
      covers b (fringeMask u p) &&
        (!centerOK u p || (offer (m true) true u p).testBit (slot (center u))))

def Grid (m : Deck) : Prop :=
  ∀ u, Box 5 u → Far u O → ∀ p ∈ queens, certRow m u p = true

def Active (m : Deck) (h : ℤ) (X w q : Pt) : Prop :=
  (h=3 ∧ Cell m true X w q) ∨
  (4≤h ∧ ∃ e, Box (h-4) e ∧ Cell m false (sub X e) w q)

end KQKLab.Ridge
