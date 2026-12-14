import LXEntry
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

/-! Slanted remote queen restoration. Coordinates d are the change in
Black's position from the initial anchor. Obligations include *all*
legal replies. The last exceptional reply uses unrestricted queens. -/
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

def warp (j : ℤ) (d : Pt) (c : ℤ) (r : ℕ) (i : ℤ) :=
  spot (after (increment (3,3) d) c r) (sub (j,j) d) (crop (sub (i,i-1) d))

def slot (d : Pt) : ℤ :=
  if d.1= -1 then 2
  else if d.1=0 then 2
  else if d.1=1 then (if d.2= -2 then -2 else if d.2=1 then 3 else 1)
  else if d.2= -1 then 0 else 1

def reach2 (d : Pt) : Bool :=
  decide ((d.1= -1 ∧ 1≤d.2) ∨ (d.1=0 ∧ 1≤d.2) ∨
          (d.1=1 ∧ (d.2= -2 ∨ 1≤d.2)) ∨ (d.1=2 ∧ d.2≠1))
def lane2 : List ℤ := [-2,-1,0,1,2]
def checkSecond (d : Pt) : Bool :=
  !reach2 d || decide (d=(2,0)) ||
    warp (-1) d (-3) (if d=(2,2) then 3 else 0) (slot d)

theorem secondMap : (lane2.all fun x=>lane2.all fun y=>checkSecond (x,y))=true := by
  decide +kernel

theorem firstA : warp (-2) (-1,0) (-2) 0 1 = true := by decide +kernel
theorem firstB : warp (-2) (-1,1) (-2) 0 1 = true := by decide +kernel

theorem wideOpen : ticket (-3,-1) (7,3) (-3) 6 all = true := by decide +kernel

theorem singleLine : (spot (after (1,-1) 0 0) (-2,-1) (5,1) &&
    spot (after (1,-1) 0 0) (-2,-1) (6,1)) = true := by decide +kernel

theorem lane2_mem {i : ℤ} (lo : -2≤i) (hi : i≤2) : i∈lane2 := by
  simp only [lane2,List.mem_cons,List.not_mem_nil,or_false];omega

theorem slot_ok {d : Pt} (bd : Box 2 d) (ok : reach2 d=true) (ne : d≠(2,0)) :
    warp (-1) d (-3) (if d=(2,2) then 3 else 0) (slot d)=true := by
  have l := List.all_eq_true.mp secondMap d.1 (lane2_mem bd.1 bd.2.1)
  have h : checkSecond d=true := List.all_eq_true.mp l d.2 (lane2_mem bd.2.2.1 bd.2.2.2)
  simpa only [checkSecond,ok,Bool.not_true,decide_eq_false ne,Bool.false_or] using h

theorem slot_range (d : Pt) : -2≤slot d ∧ slot d≤3 := by
  unfold slot;split_ifs <;> omega

#print axioms slot_ok
#print axioms singleLine
#print axioms wideOpen
end KQKLab.Push
