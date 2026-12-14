import LXApproachData
import KXPursuit
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

/-! Compact landing tests. A ring-two contact has just 16 possible
king gaps. Do not enumerate all initial placements of the queen. -/
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

def forQueen (e : ℤ) (u p w : Pt) (c : ℤ) (r : ℕ) :=
  let a := crop (sub p (sub u w))
  !spot strict w a || spot (memo (fun i=>memo
    (fun t=>horizon (locate e u w) i t.toNat) r) c) w a

theorem chosen {n k r : ℕ} {L e c : ℤ} {w q b u p : Pt}
    (hn : 18≤n) (ln : (n:ℤ)-1=2*L+e) (st : Start n w q b)
    (wk : sub w (L,L)=u) (qq : sub q (L,L)=p) (box : Box 2 (sub w b))
    (size : Box 19 (locate e u (sub w b))) (time : -12+r≤c) (pay : (n:ℤ)-1+c≤k)
    (ok : forQueen e u p (sub w b) c r=true) : Win n k w q b := by
  have wb : Box 5 (sub w b) := by unfold Box at *;omega
  have key : sub p (sub u (sub w b)) = sub q b := by
    simp only [Prod.ext_iff] at qq wk ⊢;omega
  have check : spot strict (sub w b) (crop (sub q b))=true := (strict_enter st wb).2
  simp only [forQueen,key,check,Bool.not_true,Bool.false_or,memo_eq,Int.toNat_natCast] at ok
  exact atHorizon hn st (located ln wk) size time pay (five_six wb)
    (atSpot (five_six wb) rfl rfl ok)

def shortH : List ℤ := [0,1,2,3,4]
def values (t : ℤ) : List ℤ := digits.filter fun x=>decide (-t≤x ∧ x≤t)
def trailCheck (h x v : ℤ) :=
  decide ((v≤ -2 → x=h) ∧ (2≤v → x= -h))
def lands (s t : ℤ) (f : Pt → Pt → Bool) :=
  (values s).all fun x => (values t).all fun y =>
    ring2.all fun w =>
      !(trailCheck s x w.1 && trailCheck t y w.2) || f (x,y) w

theorem ht_mem {h : ℤ} (range : 0≤h ∧ h≤4) : h∈shortH := by
  simp only [shortH,List.mem_cons,List.not_mem_nil,or_false];omega

theorem value_mem {x h : ℤ} (lo : -h≤x) (hi : x≤h) (bd : h≤8) : x∈values h := by
  rw [values,List.mem_filter,decide_eq_true_eq]
  refine ⟨?_,lo,hi⟩
  simp only [digits,List.mem_cons,List.not_mem_nil,or_false];omega

theorem landing {s t : ℤ} {f : Pt → Pt → Bool} (h : lands s t f=true)
    {n : ℕ} {w q b o : Pt} (st : Start n w q b) (box : Box 2 (sub w b))
    (bs : s≤8) (bt : t≤8)
    (x : Trail s (w.1-o.1) (b.1-o.1))
    (y : Trail t (w.2-o.2) (b.2-o.2)) :
    f (sub w o) (sub w b)=true := by
  have tx : trailCheck s (w.1-o.1) (w.1-b.1)=true := by
    rw [trailCheck,decide_eq_true_eq];unfold Trail at x;omega
  have ty : trailCheck t (w.2-o.2) (w.2-b.2)=true := by
    rw [trailCheck,decide_eq_true_eq];unfold Trail at y;omega
  have row := List.all_eq_true.mp h _ (value_mem x.1 x.2.1 bs)
  have cell := List.all_eq_true.mp row _ (value_mem y.1 y.2.1 bt)
  have ok := List.all_eq_true.mp cell _ (mem_ring st box)
  simpa only [tx,ty,Bool.and_self,Bool.not_true,Bool.false_or] using ok

def chairs (e : ℤ) : List ℤ := [e,e+2]
def stool (j : ℤ) : Pt := (0,-(if j=0 then 1 else 0))
def spanH (h : ℤ) : ℕ := if h≤1 then 2 else 0

def seatedCheck (e : ℤ) :=
  [1,2,3].all fun d : ℤ => (chairs e).all fun j => ring2.all fun w =>
    forQueen e (-d,-d) (j,j) w (d-2) 0

def ordinary (e h : ℤ) :=
  if h=0 then true else lands h h fun u w =>
    compact w (locate e u w) (-1-h) 1 all

def reserve (e h : ℤ) :=
  (chairs e).all fun j => lands h h fun u w =>
    forQueen e (plus u (stool j)) (j,j) w (-2-h) (spanH h)

def fence (u p v : Pt) :=
  decide ((0<p.2 ∧ p.2≤u.2 ∧ p.2<v.2) ∨ (p.2<0 ∧ u.2≤p.2 ∧ v.2<p.2))

def onPause (e h fee : ℤ) (p : Pt) :=
  lands (h-1) h fun u w => !fence u p (sub u w) ||
    forQueen e u p w (-1-fee-h) (spanH h)

def unplanned (e h : ℤ) :=
  (values h).all fun y => onPause e h 0 (y,y) && onPause e h 0 (-y,y)
def planned (e h : ℤ) :=
  (chairs e).all fun j => decide (j=0 ∨ h<j) || onPause e h 1 (j,j)

#print axioms landing
#print axioms chosen
end KQKLab.Push
