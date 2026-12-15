import OXInset
import HXFinite
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Matrix
namespace KQKLab.Inner

/-! Restrict the already certified exact table to a concentric square.
An upper test covers every triple in the square. A separate nonzero bit
witnesses the lower bound with the white king fixed at its corner. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def Law (n d : ℕ) : Prop :=
  (∀ w q b, Start n w q b → Inset n d w → Win n (2*n-3-n/2-d) w q b) ∧
  ∃ q b, Start n (d,d) q b ∧ ¬Win n (2*n-4-n/2-d) (d,d) q b

def block (n : ℕ) := spread n (area n) (spread n 1 1)
def offset (n d : ℕ) := (top n + pitch n*top n)*d
def onlyCorner (n d : ℕ) := block n <<< offset n d
def square (n d : ℕ) :=
  let size := n-2*d
  stretch (pitch n*top n) (stretch (top n) (block n) size) size <<< offset n d

def markLayer (n d : ℕ) :=
  (diff (start n &&& square n d) (won n (2*n-3-n/2-d)) == 0) &&
    !(diff (start n &&& onlyCorner n d) (won n (2*n-4-n/2-d)) == 0)
def layers (n : ℕ) := (List.range ((n+1)/2)).all (markLayer n)

theorem coversSquare {n d : ℕ} {w q b : Pt} (on : Inside n w q b)
    (ins : Inset n d w) : cell n (square n d) w q b := by
  unfold Inset at ins
  refine bit_lift.mpr (bit_stretch.mpr ⟨w.2-d,by omega,by omega,?_⟩)
  refine bit_stretch.mpr ⟨w.1-d,by omega,by omega,?_⟩
  refine bit_spread.mpr ⟨b,on.2.2,bit_spread.mpr ⟨q,on.2.1,bit_unit.mpr ?_⟩⟩
  simp only [pos,idx,offset,Nat.cast_add,Nat.cast_mul,Int.add_mul,Int.mul_sub,
    Int.mul_add,Int.mul_assoc]
  omega

theorem fromCorner {n d : ℕ} {i : ℤ} (a : bit (onlyCorner n d) i) :
    ∃ q b, OnBoard n q ∧ OnBoard n b ∧ i=pos n (d,d) q b := by
  obtain ⟨b,ob,t⟩ := bit_spread.mp (bit_lift.mp a)
  obtain ⟨q,oq,v⟩ := bit_spread.mp t
  have e := bit_unit.mp v
  refine ⟨q,b,oq,ob,?_⟩
  simp only [pos,idx,offset,Nat.cast_add,Nat.cast_mul,Int.add_mul,Int.mul_add,
    Int.mul_assoc] at e ⊢
  omega

private theorem nonemptyBit {a : ℕ} (nz : a≠0) : ∃ i, bit a i := by
  by_contra h
  apply nz
  apply Nat.eq_of_testBit_eq
  intro i
  have miss : ¬ bit a (i:ℤ) := fun x => h ⟨_,x⟩
  simpa [bit] using miss

theorem layer_ok {n d : ℕ} (room : 2*d<n) (hi : n≤17) (test : markLayer n d=true) :
    Law n d := by
  simp only [markLayer,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,beq_iff_eq] at test
  obtain ⟨full,existsBit⟩ := test
  constructor
  · intro w q b st ins
    have a : Inside n w q b := ⟨st.1,st.2.1,st.2.2.1⟩
    suffices cell n (won n (2*n-3-n/2-d)) w q b from ((exactly hi _ a).mp this).2
    by_contra bad
    have z := bit_diff.mpr ⟨bit_and.mpr ⟨(start_ok hi a).mpr st,coversSquare a ins⟩,bad⟩
    rw [full] at z;exact bit_empty z
  obtain ⟨i,bitAt⟩ := nonemptyBit existsBit
  obtain ⟨yes,miss⟩ := bit_diff.mp bitAt
  obtain ⟨legal,single⟩ := bit_and.mp yes
  obtain ⟨q,b,oq,ob,eq⟩ := fromCorner single
  subst i
  have a : Inside n (d,d) q b := ⟨by simp [OnBoard];omega,oq,ob⟩
  have st := (start_ok hi a).mp legal
  exact ⟨q,b,st,fun win=>miss ((exactly hi _ a).mpr ⟨st,win⟩)⟩

theorem all_layers {n d : ℕ} (room : 2*d<n) (hi : n≤17) (ok : layers n=true) :
    Law n d := layer_ok room hi (List.all_eq_true.mp ok d (List.mem_range.mpr (by omega)))

#print axioms all_layers
end KQKLab.Inner
