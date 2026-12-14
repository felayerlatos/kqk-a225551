import LXEntry
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def rookCut := diff all (dotQ (-2,-6))
def under5 := qs (-4,-6) (4,6) ||| qs (-6,-4) (6,4)
def forkGap (w : Pt) := decide (w=(-2,-1) ∨ w=(-1,-2))
def negGap (u : Pt) := max (-u.1) (-u.2)
def shallow (e : ℤ) (u w : Pt) :=
  if e=1 ∧ u=(-1,-1) ∧ w=(-2,-2) then (6:ℕ) else 3
def compact (w x : Pt) (c : ℤ) (r : ℕ) (m : ℕ) :=
  limited (strict &&& ks w w &&& m)
    (memo (fun a => memo (fun t => horizon x a t.toNat) r) c)

theorem compact_eq (w x : Pt) (c : ℤ) (r : ℕ) (m : ℕ) :
    compact w x c r m=ticket w x c r m := by simp [compact,ticket,memo_eq]

def prepSquare (e : ℤ) (u w : Pt) :=
  decide (u=O) || (decide (e=1 ∧ u=(-1,-1)) && forkGap w) ||
  compact w (locate e u w) (negGap u-1) (shallow e u w) all
def left3 : List ℤ := [-3,-2,-1,0]
def preparation (e : ℤ) := left3.all fun x=>left3.all fun y=>ring2.all (prepSquare e (x,y))

def plainSquare (e : ℤ) (w : Pt) :=
  (decide (e=1) && (forkGap w || decide (w=(-2,-2)))) ||
    ticket w (locate e O w) (-1) 1 all

theorem sideLine : ticket (-2,-1) (1,-1) 0 1 rookCut=true := by decide +kernel
theorem middle : ticket (-2,-2) (3,3) (-1) 2 under5=true := by decide +kernel
theorem basics : (flags.all fun e=>ring2.all (plainSquare e))=true := by decide +kernel

theorem pre0 : preparation 0=true := by decide +kernel
theorem pre1 : preparation 1=true := by decide +kernel

#print axioms pre0
#print axioms pre1
end KQKLab.Push
