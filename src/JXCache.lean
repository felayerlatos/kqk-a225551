import JXPortal
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

/-! The extra finite dispatch replaces paths of additions by canonical
small literals before kernel reduction. It is propositionally the identity. -/
set_option maxHeartbeats 2000000
def memo (t : ℤ → ℕ) (x : ℤ) : ℕ :=
  if x≤(0) then
    if x≤(-10) then
      if x≤(-15) then
        if x≤(-17) then
          if x≤(-18) then
            if x≤(-19) then
              if x=-19 then t (-19) else t x
            else
              if x=-18 then t (-18) else t x
          else
            if x=-17 then t (-17) else t x
        else
          if x≤(-16) then
            if x=-16 then t (-16) else t x
          else
            if x=-15 then t (-15) else t x
      else
        if x≤(-12) then
          if x≤(-13) then
            if x≤(-14) then
              if x=-14 then t (-14) else t x
            else
              if x=-13 then t (-13) else t x
          else
            if x=-12 then t (-12) else t x
        else
          if x≤(-11) then
            if x=-11 then t (-11) else t x
          else
            if x=-10 then t (-10) else t x
    else
      if x≤(-5) then
        if x≤(-7) then
          if x≤(-8) then
            if x≤(-9) then
              if x=-9 then t (-9) else t x
            else
              if x=-8 then t (-8) else t x
          else
            if x=-7 then t (-7) else t x
        else
          if x≤(-6) then
            if x=-6 then t (-6) else t x
          else
            if x=-5 then t (-5) else t x
      else
        if x≤(-2) then
          if x≤(-3) then
            if x≤(-4) then
              if x=-4 then t (-4) else t x
            else
              if x=-3 then t (-3) else t x
          else
            if x=-2 then t (-2) else t x
        else
          if x≤(-1) then
            if x=-1 then t (-1) else t x
          else
            if x=0 then t (0) else t x
  else
    if x≤(10) then
      if x≤(5) then
        if x≤(3) then
          if x≤(2) then
            if x≤(1) then
              if x=1 then t (1) else t x
            else
              if x=2 then t (2) else t x
          else
            if x=3 then t (3) else t x
        else
          if x≤(4) then
            if x=4 then t (4) else t x
          else
            if x=5 then t (5) else t x
      else
        if x≤(8) then
          if x≤(7) then
            if x≤(6) then
              if x=6 then t (6) else t x
            else
              if x=7 then t (7) else t x
          else
            if x=8 then t (8) else t x
        else
          if x≤(9) then
            if x=9 then t (9) else t x
          else
            if x=10 then t (10) else t x
    else
      if x≤(15) then
        if x≤(13) then
          if x≤(12) then
            if x≤(11) then
              if x=11 then t (11) else t x
            else
              if x=12 then t (12) else t x
          else
            if x=13 then t (13) else t x
        else
          if x≤(14) then
            if x=14 then t (14) else t x
          else
            if x=15 then t (15) else t x
      else
        if x≤(17) then
          if x≤(16) then
            if x=16 then t (16) else t x
          else
            if x=17 then t (17) else t x
        else
          if x≤(18) then
            if x=18 then t (18) else t x
          else
            if x=19 then t (19) else t x

theorem memo_eq (t : ℤ → ℕ) (x : ℤ) : memo t x = t x := by
  unfold memo;repeat' first | split | rfl | (subst x; rfl)

def atPoint (t : Pt → ℕ) (z : Pt) :=
  memo (fun x => memo (fun y => t (x,y)) z.2) z.1

theorem atPoint_eq (t : Pt → ℕ) (z : Pt) : atPoint t z=t z := by simp [atPoint,memo_eq]

def plates : ℕ → Pt → ℕ
  | 0 => fun _ => 0
  | k+1 => atPoint fun z => fieldAt z &&& previous (portal (plates k) z)

theorem plates_eq (k : ℕ) : plates k=edgeLayer k := by
  induction k with
  | zero => funext z;rfl
  | succ k ih => funext z;rw [plates,atPoint_eq,edgeLayer,ih]

theorem plates_sound {n : ℕ} (hn : 18≤n) (k : ℕ) {b : Pt} (ob : OnBoard n b) :
    Sound n k b (plates k (wall n b)) := by
  rw [plates_eq];exact edge_sound hn k ob
#print axioms plates_sound
end KQKLab.Push
