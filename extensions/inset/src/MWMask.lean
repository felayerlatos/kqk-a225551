import MWRows
/-! Finite bit-mask interface. A position X maps to bit 136+x+16y.
Only values inside [-7,7]² are decoded; a shift always translates by a unit.
Every decoded successor is masked by the actual 9×9 square. -/
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt sm Far)
open KQKLab.Local
namespace KQKLab.Tile

abbrev Table := ℕ → ℕ → ℕ
abbrev opp (a : Pt) : Pt := (-a.1,-a.2)
def slot (X : Pt) : ℕ := (136+X.1+16*X.2).toNat
def lit (m : ℕ) (X : Pt) : Prop := m.testBit (slot X) = true
def mark (X : Pt) : ℕ := 2 ^ slot X
def rowBits (n : ℕ) := (2^9-1 : ℕ) <<< n
def rect : ℕ :=
  rowBits 68 ||| rowBits 84 ||| rowBits 100 ||| rowBits 116 ||| rowBits 132 |||
  rowBits 148 ||| rowBits 164 ||| rowBits 180 ||| rowBits 196
def push (v : Pt) (m : ℕ) : ℕ := (m <<< (17+v.1+16*v.2).toNat) >>> 17
def total (vs : List Pt) (f : Pt → ℕ) : ℕ :=
  vs.foldr (fun v t => f v ||| t) 0
def enlarge (m : ℕ) : ℕ := total (O::dirs) (fun v => push v m)
def covers (base demand : ℕ) : Bool := (base &&& demand) == demand

def small (r : ℤ) (v : Pt) : Bool :=
  decide (-r ≤ v.1 ∧ v.1 ≤ r ∧ -r ≤ v.2 ∧ v.2 ≤ r)
def wide (u v : Pt) : Bool := !(small 1 (sub u v))
def nextTo (u v : Pt) : Bool := (u != v) && small 1 (sub u v)
def ray (p v : Pt) : Bool :=
  p.1 == v.1 || p.2 == v.2 || p.1+p.2 == v.1+v.2 || p.1-p.2 == v.1-v.2
def code (v : Pt) : ℕ := if small 3 v then (24+v.1+7*v.2).toNat else 49
def tile (m : Table) (w q : Pt) : ℕ := m (code w) (code q) &&& rect

/-- All Y=W'+B−2C such that one black move covers Y in the base mask. -/
def replies (m : Table) (u p : Pt) : ℕ :=
  total dirs fun d =>
    if wide u d && !ray p d then push (opp d) (tile m (sub u d) (sub p d)) else 0

/-- Demand from a queen slide. Far queens are given every possible destination. -/
def slides (m : Table) (u p : Pt) : ℕ :=
  let i := code u
  (m i 49 ||| total sources fun q =>
    if !small 4 p || ray q p then m i (code q) else 0) &&& rect

/-- Demand from a king step with a stationary, unaligned queen. -/
def walks (m : Table) (u p : Pt) : ℕ :=
  if ray p O then 0 else
    total dirs fun a =>
      let w := sub u a
      if small 4 u && small 4 p && w == p then 0 else push a (tile m w p)

/-- Height-three positions have one of two shapes; their queen is remote. -/
def seedMoves (u p : Pt) : ℕ :=
  (if u = (-3,0) then mark (1,0) else 0) |||
  (if u = (0,-3) then mark (0,1) else 0) |||
  (if !small 3 p && !ray p O && nextTo (-3,0) u then mark (plus u (4,0)) else 0) |||
  (if !small 3 p && !ray p O && nextTo (0,-3) u then mark (plus u (0,4)) else 0)

def ports (u p : Pt) : ℕ :=
  if ray p O then 0 else
  let x := !(u == (0,-2) && p == (-1,2))
  let y := !(u == (-2,0) && p == (2,-1))
  let edge := !small 4 u || sm u == -2
  enlarge (mark O) |||
  (if u != (0,2) && x then mark (2,0) else 0) |||
  (if u != (2,0) && y then mark (0,2) else 0) |||
  (if x then mark (2,1) else 0) |||
  (if u != (0,2) then mark (2,-1) else 0) |||
  (if y then mark (1,2) else 0) |||
  (if u != (2,0) then mark (-1,2) else 0) |||
  (if edge && p.2 != 1 then mark (2,-2) else 0) |||
  (if edge && p.1 != 1 then mark (-2,2) else 0)

def skip (u p : Pt) : Bool := small 4 u && u == p
def capture (u p : Pt) : Bool := nextTo O p && wide u p
def verifyRow (m : Table) (u p : Pt) : Bool :=
  if skip u p || capture u p then true else
    let b := replies m u p
    covers b (ports u p ||| seedMoves u p) &&
    covers (enlarge b) (slides m u p ||| walks m u p)

def Closed (m : Table) : Prop := ∀ u ∈ kings, ∀ p ∈ queens, verifyRow m u p = true

end KQKLab.Tile
