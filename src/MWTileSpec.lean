import MWLocal

/-! One small finite mask at height 4. Minkowski dilation transports the
mask to each larger height. Two one-turn seeds suffice at height 3. -/
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt sm Far)
open KQKLab.Local
namespace KQKLab.Tile

/-- The two extra crossings use only a pair of local states. -/
def Seed (X w q : Pt) : Prop :=
  ¬Box 3 q ∧ ((X=(1,0) ∧ w=(-3,0)) ∨ (X=(0,1) ∧ w=(0,-3)))

/-- Requirements for crossing at every L=a+z≥1. Absolute max ≤2;
at an extreme we can insist on ±1 on the other axis unless both saturate.
The size guard on u permits replacing a remote king by an arbitrary remote king. -/
def Port (u p Y : Pt) : Prop :=
  Box 1 Y ∨
  (Y=(2,0) ∧ u≠(0,2) ∧ ¬(u=(0,-2) ∧ p=(-1,2))) ∨
  (Y=(0,2) ∧ u≠(2,0) ∧ ¬(u=(-2,0) ∧ p=(2,-1))) ∨
  (Y=(2,1) ∧ ¬(u=(0,-2) ∧ p=(-1,2))) ∨
  (Y=(2,-1) ∧ u≠(0,2)) ∨
  (Y=(1,2) ∧ ¬(u=(-2,0) ∧ p=(2,-1))) ∨
  (Y=(-1,2) ∧ u≠(2,0)) ∨
  (Y=(2,-2) ∧ (¬Box 4 u ∨ sm u= -2) ∧ p.2≠1) ∨
  (Y=(-2,2) ∧ (¬Box 4 u ∨ sm u= -2) ∧ p.1≠1)
end KQKLab.Tile
