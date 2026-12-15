import JXEdgeData
import JXCache
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

set_option maxHeartbeats 1200000

/-- A lower-approximation certificate. On layer k only the preceding
decoded mask is used. We never take the unverified values as the answer. -/
def tick (k i a t : ℕ) := if k.testBit i then a ||| t else a &&& t
def decode (k : ℕ) (v : Page) :=
  let a := tick k 0 all v.b0
  let b := tick k 1 a v.b1
  let c := tick k 2 b v.b2
  let d := tick k 3 c v.b3
  tick k 4 d v.b4

def marks (k : ℕ) :=
  if k=0 then fun _ : Pt => 0 else atPoint fun z => decode k (page z)

def wallStep (k : ℕ) (z : Pt) :=
  limited (marks (k+1) z) (previous (portal (marks k) z))

def digits : List ℤ := [-8,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8]
def checkMap (f : Pt → Bool) :=
  digits.all fun x => digits.all fun y => f (x,y)
def bank (ks : List ℕ) :=
  ks.all fun k => checkMap (wallStep k)

theorem getMap {f : Pt → Bool} (h : checkMap f=true) {z : Pt} (a : Box 8 z) :
    f z=true := by
  have mem (i : ℤ) (m : -8 ≤ i ∧ i ≤ 8) : i ∈ digits := by
    simp only [digits,List.mem_cons,List.not_mem_nil,or_false];omega
  have line := List.all_eq_true.mp h z.1 (mem _ ⟨a.1,a.2.1⟩)
  exact List.all_eq_true.mp line z.2 (mem _ a.2.2)

theorem pay_bank {ks : List ℕ} (h : bank ks=true) {k : ℕ} (m : k∈ks)
    {z : Pt} (a : Box 8 z) : wallStep k z=true :=
  getMap (List.all_eq_true.mp h k m) a

def Covered : Prop := ∀ k : ℕ, k < 22 → ∀ z, Box 8 z → wallStep k z=true

theorem marks_sound (h : Covered) {n} (hn : 18≤n) {k : ℕ} (len : k≤22)
    {b : Pt} (ob : OnBoard n b) : Sound n k b (marks k (wall n b)) := by
  induction k generalizing b with
  | zero => exact sound_empty
  | succ k ih =>
    have goal : Sound n (k+1) b (previous (portal (marks k) (wall n b))) := by
      apply previous_sound (portal_fit hn ob)
      refine respond_finish ?_ ?_ (portal_live hn ob) ?_
      · intro v ov adj
        apply (next_ok hn ob (dir_box (deltas adj))).mpr
        rwa [plus_sub]
      · intro w q h;exact (pAnd.mp (pAnd.mp h).1).1
      · intro v ov adj w q box hit
        exact ih (by omega) ov w q box (mix_ok hn ob ov adj hit)
    intro w q box hit
    exact goal w q box (included (h k len _ (ridged hn ob)) hit)

#print axioms marks_sound
end KQKLab.Push
