import MWLocal
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
namespace KQKLab.Push

/- Relative coordinates at the black king. A 6 means "at least 6"; an
   unchanged saturated coordinate keeps its actual value. -/
def sat (x : ℤ) := max (-6) (min 6 x)
def crop (q : Pt) : Pt := (sat q.1,sat q.2)
def mid (x : ℤ) : Prop := -5 ≤ x ∧ x ≤ 5
def Axis (q v : Pt) : Prop := q.1=v.1 ∨ q.2=v.2
def Strip (p : Pt) : Prop := (-3 ≤ p.1 ∧ p.1 ≤ 3) ∨ (-3 ≤ p.2 ∧ p.2 ≤ 3)
def Tail (p : Pt) : Prop := ¬Box 5 p
def Compatible (q p : Pt) : Prop :=
  ((crop q).1=p.1 ∧ mid p.2) ∨ ((crop q).2=p.2 ∧ mid p.1) ∨ (Box 5 (crop q) ∧ Box 5 p)
def expand (q p : Pt) : Pt :=
  (if (crop q).1=p.1 then q.1 else p.1,if (crop q).2=p.2 then q.2 else p.2)
end KQKLab.Push
