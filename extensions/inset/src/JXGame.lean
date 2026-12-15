import JXLift
import JXInside
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

set_option maxHeartbeats 1000000
/-- The promise also excludes a capture. This requirement is unconditional;
a captured position isn't a legal Start. -/
def Sound (n k : ℕ) (b : Pt) (m : ℕ) : Prop :=
  ∀ w q, Box 6 (sub w b) → LocalBit m w q b →
    q≠b ∧ (Start n w q b → Win n k w q b)

def Finish (n k : ℕ) (b : Pt) (m : ℕ) : Prop :=
  ∀ w q u p, Start n w q b → WMove n w q b u p → Box 5 (sub u b) →
    LocalBit m u p b → Win n (k+1) w q b

theorem sound_empty {n k b} : Sound n k b 0 :=
  fun _ _ _ h => (bit_empty h).elim

theorem weaken {n k l b m} (h : Sound n k b m) (le : k≤l) : Sound n l b m := by
  intro w q box hit
  obtain ⟨ne,win⟩:=h w q box hit
  exact ⟨ne,fun st=>KnightRun.liftBudget (win st) le⟩

theorem previous_sound {n k b m} (fit : Allowed n b m) (done : Finish n k b m) :
    Sound n (k+1) b (previous m) := by
  intro w q box hit
  have pd := pad_of (show Pairs (sub w b) (crop (sub q b)) from ⟨box,crop_in _⟩)
  have raw := (pDiff.mp (pAnd.mp hit).1).1
  obtain ⟨bw,_,_,away,_⟩ := (post_ok pd).mp raw
  refine ⟨fun eq=>away ?_,?_⟩
  · rw [eq,sub_self,shrink (by simp [Box])]
  intro st
  obtain ⟨u,p,mv,bu,h⟩ := previous_ok st fit bw hit
  exact done w q u p st mv bu h

theorem deltas {b v : Pt} (a : KAdj b v) : sub v b∈dirs := by
  simp [dirs,Prod.ext_iff,KAdj,abs_le,ne_eq] at a ⊢;omega
theorem go_delta {b d : Pt} (a : d∈dirs) : KAdj b (plus b d) := by
  apply adj_iff.mpr;exact ⟨d,a,by simp [go]⟩

def Active (n : ℕ) (b : Pt) (m : ℕ) : Prop :=
  ∀ u p, OnBoard n u → OnBoard n p → p ≠ b → Far u b →
    Box 5 (sub u b) → LocalBit m u p b → Attacked u p b ∨ ∃ v, BMove n u p b v

theorem respond_finish {n k : ℕ} {b : Pt} {e : Pt → Bool} {m : ℕ} {t : Pt → ℕ}
    (legal : ∀ v, OnBoard n v → KAdj b v → e (sub v b) = true)
    (shape : ∀ w q, pick m w q → pick postMask w q)
    (live : Active n b m)
    (next : ∀ v, OnBoard n v → KAdj b v → Sound n k v (t (sub v b))) :
    Finish n k b (respond e m t) := by
  intro w q u p st mv box hit
  obtain ⟨ou,op,_,ne,f⟩ := KCentral.placed st mv
  have seen := (pDiff.mp hit).1
  refine ⟨u,p,mv,live u p ou op ne f box seen,?_⟩
  intro v reply
  obtain ⟨ov,a,nd,na,openv⟩ := reply
  have r : BMove n u p b v := ⟨ov,a,nd,na,openv⟩
  have dir := deltas a
  have on : Pairs (sub u b) (crop (sub p b)) := ⟨five_six box,crop_in _⟩
  have sep : Far (sub u b) (sub v b) := by
    have fv := KCentral.farOf nd na
    simp only [Far] at fv ⊢;omega
  have safe : sub v b = sub p b ∨ ¬ Attacked (sub u b) (sub p b) (sub v b) :=
    openv.imp sub_same.mpr (translated (b:=b)).not.mp
  have attack := reply_ok box (dir_box dir) (shape _ _ seen) sep safe
  have kid := respond_ok on hit dir (legal v ov a) attack
  have refl (t : Pt) : sub (sub t b) (sub v b)=sub t v := by simp [sub]
  rw [refl,refl] at kid
  have bv : Box 6 (sub u v) := by simp [Box,KAdj,abs_le] at a box ⊢;omega
  obtain ⟨nq,win⟩ := next v ov a u p bv kid
  exact ⟨nq.symm,win (KCentral.nextStart st mv r nq.symm)⟩

theorem open_fit {n b t} (room : KCentral.depth n 5 b) :
    Allowed n b (inOpen t) := by
  intro u p pd hit
  have h := (pDiff.mp hit).1
  have bw := ((post_ok pd).mp h).1
  refine ⟨h,?_⟩
  simp only [KCentral.depth,Box,Room,mid,OnBoard,Nat.cast_ofNat] at room bw ⊢
  omega

theorem open_finish {n k b t} (hn : 18≤n) (room : KCentral.depth n 5 b)
    (next : ∀ v, OnBoard n v → KAdj b v → Sound n k v (t (sub v b))) :
    Finish n k b (inOpen t) := by
  refine respond_finish (fun _ _ _=>rfl) (fun _ _ h=>h) ?_ next
  intro u p ou op ne f _ _
  have r : KCentral.depth n 1 b := by unfold KCentral.depth at room ⊢;omega
  have ob : OnBoard n b := by unfold KCentral.depth at room;unfold OnBoard;omega
  exact interior_live (by omega) ou op ob f ne r

theorem open_sound {n k b t} (hn : 18≤n) (room : KCentral.depth n 5 b)
    (next : ∀ v, OnBoard n v → KAdj b v → Sound n k v (t (sub v b))) :
    Sound n (k+1) b (previous (inOpen t)) :=
  previous_sound (open_fit room) (open_finish hn room next)

#print axioms respond_finish
#print axioms open_sound
end KQKLab.Push
