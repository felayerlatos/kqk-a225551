import KBase

/-! The remaining, board-free game. All vectors are in ℤ², origin = old black king.
There is no Win, no board size and no upper bound on the white-queen displacement.
We allow more white actions and demand unshielded black destinations. -/
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
namespace KQKLab.Local

abbrev O : Pt := (0,0)
abbrev plus (a b : Pt) : Pt := (a.1+b.1,a.2+b.2)
abbrev sub (a b : Pt) : Pt := (a.1-b.1,a.2-b.2)
def Box (h : ℤ) (x : Pt) : Prop :=
  -h ≤ x.1 ∧ x.1 ≤ h ∧ -h ≤ x.2 ∧ x.2 ≤ h
abbrev Policy := ℤ → Pt → Pt → Pt → Prop
/-- Y = W' + B − 2C before the black reply, u = W' − B, p = Q' − B. -/
def Escape (G : Policy) (h : ℤ) (Y u p : Pt) : Prop :=
  ∃ d, KAdj O d ∧ Far u d ∧
    (d=p ∨ (¬DefenseLine p d ∧ G h (plus Y d) (sub u d) (sub p d)))

/-- A and z count excess king steps and queen steps at the first crossing.
Only the initial queen's remote line mask matters; it has x−y=1 or 2. -/
def Crossing (a z : ℤ) (U V p : Pt) : Prop :=
  0≤a ∧ 0≤z ∧ U.1≤a ∧ U.2≤a ∧ -1≤sm U ∧ sm U≤0 ∧
  1≤sm V ∧ sm V≤z+2 ∧ V.1≤z+1 ∧ V.2≤z+1 ∧
  (V.1= -z → p.1≠1) ∧ (V.2= -z → p.2≠1) ∧
  (z=0 → (V=(1,1) ∨ V=(0,1)) ∧ p.1≤ -3 ∧ p.2≤ -5 ∧ p.1-p.2=1+V.2-V.1) ∧
  Far (sub U V) O ∧ ¬DefenseLine p O ∧ sub U V ≠ p

def Enters (G : Policy) : Prop :=
  ∀ a z U V p, Crossing a z U V p → Escape G (a+z+3) (plus U V) (sub U V) p

def Advances (G : Policy) : Prop :=
  ∀ h X w q u p, 3≤h → G h X w q → Far w O → ¬DefenseLine q O → w ≠ q →
    Far u O → p≠O → u≠p →
    ((KAdj w u ∧ p=q) ∨ (u=w ∧ DefenseLine q p)) →
    Escape G (h+1) (plus X (sub u w)) u p

def Certified (G : Policy) : Prop :=
  (∀ h X w q, G h X w q → Box h X) ∧ Enters G ∧ Advances G
def LocalGoal : Prop := ∃ G, Certified G
end KQKLab.Local
