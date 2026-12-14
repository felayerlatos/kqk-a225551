import FXLens
import RXActive
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest


abbrev Pack := Stage → Deck

def tip (u p : Pt) (y : ℤ) : Bool :=
  if y = -2 then bend u p else lead u y

def strut (u p : Pt) (turn : Bool) : ℕ :=
  let markAt (v : Pt) := mark (if turn then flip v else v)
  (if lag u p then markAt (-2,-1) ||| markAt (-2,0) ||| markAt (-2,1) else 0) |||
    total [(2,-2),(2,-1),(2,0),(2,1)] fun v => if tip u p v.2 then markAt v else 0

def landing (u p : Pt) : ℕ :=
  if ray p O then 0 else enlarge (mark O) ||| strut u p false ||| strut (flip u) (flip p) true

def inspect (m : Pack) (u p : Pt) : Bool :=
  if skip u p || capture u p then true else
    let e := offer (m .even false) false u p
    let o := offer (m .odd false) false u p
    let t := offer (m .two false) false u p
    let f := offer (m .one false) false u p
    covers (enlarge o) (Ridge.requireCell (m .even) false u p) &&
    covers (enlarge e &&& enlarge t) (Ridge.requireCell (m .odd) false u p) &&
    covers (enlarge f) (Ridge.requireCell (m .two) false u p) &&
    covers e (Ridge.requireCell (m .odd) true u p) &&
    covers (e &&& o &&& t &&& f) (landing u p)

def Grid (m : Pack) : Prop :=
  ∀ u, Box 5 u → Far u O → ∀ p ∈ queens, inspect m u p = true

def fenceSide (j : Stage) (a : ℕ) (w q d : Pt) : Bool :=
  let t := toll j w q
  if t = 0 then true else
    let b := push d rect
    covers (if t = 1 then b else push d b) a

def edgeTest (t : Table) (j : Stage) (w q : Pt) : Bool :=
  let a := piece t false w q
  fenceSide j a w q (-1,0) &&
    fenceSide j a (mirror w) (mirror q) (1,0) &&
    fenceSide j a w.swap q.swap (0,-1) &&
    fenceSide j a (mirror w.swap) (mirror q.swap) (0,1)

def Fence (m : Pack) : Prop :=
  ∀ j, ∀ w, Box 4 w → ∀ q ∈ ((0,4) :: sources), edgeTest (m j false) j w q = true

end KQKLab.Crest
