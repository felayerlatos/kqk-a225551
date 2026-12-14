import HXMask
open OMA.S_oeis_a225551
open KCentral (Pt Far)
namespace KQKLab.Matrix

def bit (a : ℕ) (i : ℤ) : Prop := 0 ≤ i ∧ a.testBit i.toNat = true
def cell (n a : ℕ) (w q b : Pt) := bit a (pos n w q b)
def pad (n : ℕ) (p : Pt) := -1 ≤ p.1 ∧ p.1 ≤ n ∧ -1 ≤ p.2 ∧ p.2 ≤ n
def go (q d : Pt) (k : ℕ) : Pt := (q.1+k*d.1,q.2+k*d.2)
def Inside (n : ℕ) (w q b : Pt) := OnBoard n w ∧ OnBoard n q ∧ OnBoard n b
def Tight (n a : ℕ) : Prop :=
  ∀ w q b, pad n w → pad n q → pad n b → cell n a w q b → Inside n w q b

def ClearRay (q : Pt) (gap dest : Pt → Prop) : Prop :=
  ∃ d ∈ dirs, ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2^4 ∧ dest (go q d k) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → gap (go q d j)

end KQKLab.Matrix
