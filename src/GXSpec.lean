import FXHot
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest

def tint (h : ℤ) : Stage := if h % 2 = 0 then .even else .odd
def Ground (M : Pack) : Policy := fun h X w q =>
  3 ≤ h ∧ Ridge.Active (M (tint h)) h X w q
def Entry (M : Pack) (D : Policy) : Policy := fun h X w q =>
  Ground M h X w q ∨ D h X w q

/-- The only path obstruction we need to remember for the detour is a
rightward rank slide across the white king. All other lines are overapproximated. -/
def Pass (w q p : Pt) : Prop :=
  ¬(q.2 = w.2 ∧ p.2 = w.2 ∧ q.1 < w.1 ∧ w.1 < p.1)

def Support (M : Pack) (D : Policy) : Prop :=
  (∀ h X w q, D h X w q → Box 10 (sub X w)) ∧
  (∀ h X w q u p, D h X w q → Act w q u p → Pass w q p →
    Escape (Entry M D) (h+1) (plus X (sub u w)) u p)

end KQKLab.Crest
