import MWMask
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
namespace KQKLab.Tile

def Base (m : Table) (X w q : Pt) : Prop := Box 4 X ∧ lit (tile m w q) X
def Act (w q u p : Pt) : Prop :=
  Far w O ∧ ¬DefenseLine q O ∧ w≠q ∧ Far u O ∧ p≠O ∧ u≠p ∧
    ((KAdj w u ∧ p=q) ∨ (u=w ∧ DefenseLine q p))
def Grant (m : Table) (r : ℤ) (Y u p : Pt) : Prop :=
  ∃ d, KAdj O d ∧ Far u d ∧
    (d=p ∨ (¬DefenseLine p d ∧ ∃ e, Box r e ∧
      Base m (sub (plus Y d) e) (sub u d) (sub p d)))
def LocalLaws (m : Table) : Prop :=
  (∀ Y u p, Far u O → p≠O → u≠p → ¬DefenseLine p O → Port u p Y →
    Grant m 0 Y u p) ∧
  (∀ X w q u p, Seed X w q → Act w q u p → Grant m 0 (plus X (sub u w)) u p) ∧
  (∀ X w q u p, Base m X w q → Act w q u p → Grant m 1 (plus X (sub u w)) u p)

end KQKLab.Tile
