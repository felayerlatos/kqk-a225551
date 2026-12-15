import FXColdSpec
import PXRemote
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest

/-- Timing is measured by the parity of the next white king move relative
to the centre. Q is relative to the centre, not the black king. -/
def bay (z : ℕ) (c : ℤ) (V : Pt) : Bool :=
  if z = 0 then V == (1,1) || (c == 0 && V == O) || (c == 1 && V == (0,1))
  else if z = 1 then decide (0 ≤ V.1 ∧ V.1 ≤ 2 ∧ 0 ≤ V.2 ∧ V.2 ≤ 2 ∧
    1 ≤ sm V ∧ sm V ≤ 3)
  else if z = 2 then decide (0 ≤ V.1 ∧ V.1 ≤ 2 ∧ 0 ≤ V.2 ∧ V.2 ≤ 2) ||
    V == (2,-1) || V == (-1,2) || V == (3,0) || V == (0,3)
  else decide (0 ≤ sm V ∧ sm V ≤ 4 ∧ -1 ≤ V.1 ∧ V.1 ≤ 3 ∧ -1 ≤ V.2 ∧ V.2 ≤ 3)

def firstSide (c : ℤ) (V Q : Pt) : Bool :=
  (V == (1,0) && (c == 0 || (Q.2 != 1 && Q.1 != 0))) ||
  (V == (2,0) && c == 1 && Q.1 != 1) ||
  (V == (2,1) && c == 0 && (Q == (-1,0) || sm Q == 1))

def normal (c : ℤ) (V Q : Pt) : Bool :=
  (V == (1,1) && (if c = 0 then ((Q.1 != 0 && Q.2 != 0) || small 6 Q)
       else sm Q != 1)) || firstSide c V Q || firstSide c (flip V) (flip Q)

def narrow (c : ℤ) (V Q : Pt) : Bool :=
  V == (c,2) && Q.2 == 1 && decide (Q.1 ≤ -8 ∨ Q.1 = -2)

def secondSide (V Q : Pt) : Bool :=
  (V == (2,-1) && Q == (1,2)) || (V == (3,0) && Q == (0,1))

def second (V Q : Pt) : Bool :=
  decide (0 ≤ V.1 ∧ V.1 ≤ 2 ∧ 0 ≤ V.2 ∧ V.2 ≤ 2) ||
  secondSide V Q || secondSide (flip V) (flip Q)

def third (V Q : Pt) : Bool :=
  decide ((sm V = 0 → V.1 = -1 → Q.1 ≠ 0) ∧
    (sm V = 0 → V.2 = -1 → Q.2 ≠ 0) ∧
    (V = (3,-1) → Q ≠ (2,1)) ∧ (V = (-1,3) → Q ≠ (1,2)))

def park (z : ℕ) (c : ℤ) (V Q : Pt) : Bool :=
  bay z c V && !ray Q V &&
  (if z = 1 then (!small 6 Q || sm Q == -1) &&
      (normal c V Q || narrow c V Q)
   else if z = 2 then second V Q else third V Q)

def Change (z : ℕ) (c : ℤ) (V Q : Pt) : Prop :=
  (KAdj V Q ∧ 0 ≤ sm Q) ∨
    ∃ u v, KAdj V u ∧ KAdj u v ∧ park (z+1) c u Q = true ∧
        park (z+1) (1-c) v Q = true

/-- Queen relocation. The only two holes in the third-seat table
would require a knight move from the previous queen. -/
def Shifts : Prop :=
  ∀ (z : ℕ) (c : ℤ) (V q Q : Pt), z ≤ 2 → 0 ≤ c → c ≤ 1 →
    bay z c V = true → Q ≠ V →
    (z=0 → (¬Box 6 Q ∨ sm Q = -1) ∧ (Q.2 = 1 → Q.1 ≤ -8 ∨ Q.1 = -2)) →
    (z=2 → second V q = true ∧ DefenseLine q Q) → Change z c V Q

end KQKLab.Crest
