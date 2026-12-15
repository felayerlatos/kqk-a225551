import JXEdgeCert
import JXFlowData
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

set_option maxHeartbeats 1500000

inductive Face where | r | u | l | d
  deriving DecidableEq,Repr
def faces : List Face := [.r,.u,.l,.d]

def project (f : Face) (p : Pt) : ℤ :=
  match f with
  | .r => p.1
  | .u => p.2
  | .l => -p.1
  | .d => -p.2
def dist (n : ℕ) (b : Pt) (f : Face) : ℤ :=
  match f with
  | .r => n-1-b.1
  | .u => n-1-b.2
  | .l => b.1
  | .d => b.2
def sheet (f : Face) (c : ℤ) : ℕ :=
  match f with
  | .r => east c
  | .u => north c
  | .l => west c
  | .d => south c
def offer (f : Face) (c : ℤ) : ℕ :=
  if c < -1 then 0 else sheet f (min 6 c)
def nextCost (f : Face) (c : ℤ) (d : Pt) := c-1+2*project f d
def shiftOffer (f : Face) (c : ℤ) (d : Pt) := offer f (nextCost f c d)
def capDist (z : Pt) (f : Face) : ℤ := 8-max 0 (project f z)
def side3 (z : Pt) : Bool :=
  decide ((-3≤z.1 ∧ z.1≤3 ∧ -3≤z.2 ∧ z.2≤3) ∧
    (z.1= -3 ∨ z.1=3 ∨ z.2= -3 ∨ z.2=3))
def across : List ℤ := [-3,-2,-1,0,1,2,3]
def circ (a : Pt → Bool) :=
  across.all fun x => across.all fun y => !side3 (x,y) || a (x,y)
def charges : List ℤ := [-1,0,1,2,3,4,5,6]
def confirm (f : Face) (c : ℤ) : Bool :=
  limited (sheet f c) (previous (inOpen (shiftOffer f c))) &&
  circ (fun z=>limited (sheet f c) (shelf z (2*capDist z f+c)))
def axes : Bool := faces.all fun f => charges.all (confirm f)

theorem face_mem (f : Face) : f∈faces := by cases f <;> decide
theorem range_ok {x : ℤ} (m : -3≤x ∧ x≤3) : x∈across := by
  simp only [across,List.mem_cons,List.not_mem_nil,or_false];omega
theorem circ_ok {p : Pt → Bool} {z : Pt} (h : circ p = true) (e : side3 z = true) :
    p z = true := by
  have a := e
  rw [side3,decide_eq_true_eq] at a
  have i := List.all_eq_true.mp h z.1 (range_ok ⟨a.1.1,a.1.2.1⟩)
  have j := List.all_eq_true.mp i z.2 (range_ok a.1.2.2)
  change (!side3 z || p z)=true at j
  simpa only [e,Bool.not_true,Bool.false_or] using j
theorem charge_ok {c : ℤ} (a : -1≤c) (b : c≤6) : c∈charges := by
  simp only [charges,List.mem_cons,List.not_mem_nil,or_false];omega

theorem confirmed {f : Face} {c : ℤ} (h : axes=true) (lo : -1≤c) (hi : c≤6) :
    limited (sheet f c) (previous (inOpen (shiftOffer f c)))=true ∧
    ∀ z, side3 z=true → limited (sheet f c) (shelf z (2*capDist z f+c))=true := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h f (face_mem f)) c (charge_ok lo hi))
  exact ⟨a,fun _ e=>circ_ok b e⟩

theorem charge_cap {n : ℕ} {b : Pt} (hn : 18≤n) (ob : OnBoard n b) (f : Face) :
    capDist (wall n b) f ≤ dist n b f := by
  cases f <;> simp only [capDist,project,wall,ridge,dist,OnBoard] at * <;> omega

theorem five {n : ℕ} {b : Pt} (hn : 18≤n) (a : KCentral.depth n 5 b)
    (m : ¬ KCentral.depth n 6 b) : side3 (wall n b)=true := by
  rw [side3,decide_eq_true_eq]
  simp only [KCentral.depth,Nat.cast_ofNat,wall,ridge] at *;omega

theorem atLeast {n : ℕ} {b : Pt} (a : KCentral.depth n 5 b) (f : Face) :
    5≤dist n b f := by
  cases f <;> simp only [KCentral.depth,Nat.cast_ofNat,dist] at * <;> omega

theorem local_price (b v : Pt) (n : ℕ) (f : Face) (c : ℤ) :
    2*dist n v f + nextCost f c (sub v b) = 2*dist n b f + c-1 := by
  cases f <;> simp only [dist,nextCost,project] <;> omega

#print axioms confirmed
#print axioms local_price
end KQKLab.Push
