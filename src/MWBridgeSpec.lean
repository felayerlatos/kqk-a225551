import MWColdSpec
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Seats sm Far)
namespace KQKLab.Cold
def Safe (n s z : ℕ) (q b : Pt) : Prop :=
  OnBoard n b ∧
  2*(s:ℤ)+1 ≤ sm b ∧ sm b ≤ 2*(s:ℤ)+z+2 ∧
  b.1 ≤ (s:ℤ)+z+1 ∧ b.2 ≤ (s:ℤ)+z+1 ∧
  (b.1 = (s:ℤ)-z → q.1 ≠ b.1+1) ∧ (b.2 = (s:ℤ)-z → q.2 ≠ b.2+1) ∧
  (z=0 → q=(1,0) ∧ (b=((s:ℤ)+1,(s:ℤ)+1) ∨ b=((s:ℤ),(s:ℤ)+1)))
def Pair (n s z : ℕ) (q b : Pt) : Prop :=
  Safe n s z q b ∧ ¬DefenseLine q b ∧
    ∃ v, KAdj b v ∧ Safe n s z q v ∧ ¬DefenseLine q v
def InCold (s : ℕ) (w : Pt) := sm w ≤ 2*(s:ℤ)-2
def Route (n s z : ℕ) (w q b : Pt) :=
  (KAdj b q ∧ Far w q) ∨ Seats b q (Safe n s (z+1) q)
end KQKLab.Cold
