import PXSeat
import MWGrants
/-! Second entrance: direction is preserved even for remote kings.
Queen coding, coordinates, shifts and their semantics come from the first proof.
true indexes the height-three sheet; false the height-four sheet. -/
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile
namespace KQKLab.Launch

abbrev Deck := Bool → Table
def trim (n x : ℤ) : ℤ := max (-n) (min n x)
def snap (n : ℤ) (u : Pt) : Pt := (trim n u.1,trim n u.2)
def label (w : Pt) : ℕ := (40+trim 4 w.1+9*trim 4 w.2).toNat

def shortRow (n : ℕ) := (2^7-1 : ℕ) <<< n
def square3 : ℕ :=
  shortRow 85 ||| shortRow 101 ||| shortRow 117 ||| shortRow 133 |||
  shortRow 149 ||| shortRow 165 ||| shortRow 181
def window (low : Bool) := if low then square3 else rect
def radius (low : Bool) : ℤ := if low then 3 else 4
def piece (m : Table) (low : Bool) (w q : Pt) : ℕ :=
  m (label w) (code q) &&& window low
def offer (m : Table) (low : Bool) (u p : Pt) : ℕ :=
  total KQKLab.Tile.dirs fun d =>
    if wide u d && !ray p d then push (opp d) (piece m low (sub u d) (sub p d)) else 0

def askSlide (m : Table) (low : Bool) (u p : Pt) : ℕ :=
  let i := label u
  (m i 49 ||| total sources fun q =>
    if !small 4 p || ray q p then m i (code q) else 0) &&& window low

def askWalk (m : Table) (low : Bool) (u p : Pt) : ℕ :=
  if ray p O then 0 else
    total KQKLab.Tile.dirs fun a =>
      let w := sub u a
      if small 4 u && small 4 p && w == p then 0 else push a (piece m low w p)
def ask (m : Deck) (low : Bool) (u p : Pt) := askSlide (m low) low u p ||| askWalk (m low) low u p

/-- The only height-two exceptions. The queen cannot see the square opposite
the white king, so we need not grant it a slide to that one square. -/
def Spark (X w q : Pt) : Prop :=
  X=O ∧ ¬Box 4 q ∧
  ((w=(-2,0) ∧ ¬DefenseLine q (2,0)) ∨ (w=(0,-2) ∧ ¬DefenseLine q (0,2)))

def sparks (u p : Pt) : ℕ :=
  (if u == (-2,0) && p != (2,0) then mark O else 0) |||
  (if u == (0,-2) && p != (0,2) then mark O else 0) |||
  (if !small 4 p && !ray p O && nextTo (-2,0) u then mark (sub u (-2,0)) else 0) |||
  (if !small 4 p && !ray p O && nextTo (0,-2) u then mark (sub u (0,-2)) else 0)

def testRow (m : Deck) (u p : Pt) : Bool :=
  if skip u p || capture u p then true else
    let b := offer (m false) false u p
    covers b (ask m true u p) && covers (enlarge b) (ask m false u p) &&
      covers (offer (m true) true u p) (sparks u p)

def Stable (m : Deck) : Prop :=
  ∀ u, Box 5 u → Far u O → ∀ p ∈ queens, testRow m u p = true

def Cell (m : Deck) (low : Bool) (X w q : Pt) : Prop :=
  Box (radius low) X ∧ lit (piece (m low) low w q) X

def Live (m : Deck) (h : ℤ) (X w q : Pt) : Prop :=
  (h=2 ∧ Spark X w q) ∨ (h=3 ∧ Cell m true X w q) ∨
  (4≤h ∧ ∃ e, Box (h-4) e ∧ Cell m false (sub X e) w q)

def Award (m : Deck) (low : Bool) (r : ℤ) (Y u p : Pt) : Prop :=
  ∃ d, KAdj O d ∧ Far u d ∧
    (d=p ∨ (¬DefenseLine p d ∧ ∃ e, Box r e ∧
      Cell m low (sub (plus Y d) e) (sub u d) (sub p d)))

end KQKLab.Launch
