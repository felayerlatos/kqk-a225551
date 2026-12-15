import JXPortal
import Lean.Elab.Term
open KCentral (Pt)
open KQKLab.Matrix
namespace KQKLab.Push
set_option maxHeartbeats 100000000
set_option maxRecDepth 8000
structure Page where
  b0 : ℕ
  b1 : ℕ
  b2 : ℕ
  b3 : ℕ
  b4 : ℕ
def zi (z : Pt) := (z.1+8).toNat*17+(z.2+8).toNat
def zs (i : Nat) : Pt := ((i/17:Nat)-8,(i%17:Nat)-8)
def projCost (i : Nat) (z : Pt) := [z.1,z.2,-z.1,-z.2][i]!
def buildNumbers : Array Nat := Id.run do
  let mut t : Array (Array Nat) := #[Array.replicate 289 0]
  for k in [:22] do
    let r := t[k]!
    let mut v := #[]
    for i in [:289] do
      let z := zs i
      v := v.push (fieldAt z &&& previous (portal (fun y => r[zi y]!) z))
    t := t.push v
  let mut a := #[]
  for i in [:289] do
    for j in [:5] do
      let mut m := 0
      for k in [:22] do
        if (30-k).testBit j then m := m ||| (t[k+1]![i]! ^^^ t[k]![i]!)
      a := a.push m
  for f in [:4] do
    let mut b := #[]
    for c in [:8] do
      let mut v := initial
      for i in [:289] do
        let z := zs i
        if max z.1.natAbs z.2.natAbs = 3 then
          let k := 2*(8-(projCost f z).toNat)+c-1
          v := v &&& (t[k]![i]! ||| diff all (fieldAt z))
      b := b.push v
    for _ in [:60] do
      let mut v := #[]
      for c in [:8] do
        let o (d : Pt) :=
          let k : Int := c-1+2*projCost f d
          if k<0 then 0 else b[min 7 k.toNat]!
        v := v.push (b[c]! &&& previous (inOpen o))
      if b == v then break
      b := v
    a := a ++ b
  return a
def flat (n : Nat) (_ : Nat) := n
def splitAtN (j : Nat) (a b : Nat → Nat) (i : Nat) := if i < j then a i else b i
open Lean in
def toTree (a : Array Nat) (i j : Nat) : Nat → Expr
  | 0 => mkApp (mkConst ``flat) (mkRawNatLit a[i]!)
  | t+1 => if j ≤ i+1 then mkApp (mkConst ``flat) (mkRawNatLit a[i]!)
           else let m := (i+j)/2
                mkApp3 (mkConst ``splitAtN) (mkRawNatLit m) (toTree a i m t) (toTree a m j t)

elab "makeWall%" : term => return toTree buildNumbers 0 1477 12
def table512 : Nat → Nat := makeWall%
def page (z : Pt) : Page :=
  let i := zi z * 5
  ⟨table512 i, table512 (i+1), table512 (i+2), table512 (i+3), table512 (i+4)⟩
def arrow512 (i : Nat) (d : Int) :=
  if d < -1 then 0 else table512 (1445+i*8+min 7 (d+1).toNat)
def east := arrow512 0
def north := arrow512 1
def west := arrow512 2
def south := arrow512 3
end KQKLab.Push
