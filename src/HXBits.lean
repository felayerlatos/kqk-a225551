import HXSpec
open OMA.S_oeis_a225551
open KCentral (Pt Far)
namespace KQKLab.Matrix

set_option maxHeartbeats 800000

theorem bit_or {a b : ℕ} {i : ℤ} : bit (a ||| b) i ↔ bit a i ∨ bit b i := by
  simp [bit];tauto

theorem bit_and {a b : ℕ} {i : ℤ} : bit (a &&& b) i ↔ bit a i ∧ bit b i := by
  simp [bit];tauto

theorem bit_diff {a b : ℕ} {i : ℤ} : bit (diff a b) i ↔ bit a i ∧ ¬ bit b i := by
  unfold diff bit
  rw [Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i.toNat <;> cases b.testBit i.toNat <;> simp

@[simp] theorem bit_empty {i : ℤ} : ¬bit 0 i := by simp [bit]
@[simp] theorem bit_unit {i : ℤ} : bit 1 i ↔ i = 0 := by
  rw [show (1:ℕ)=2^0 by rfl]
  simp only [bit,Nat.testBit_two_pow,decide_eq_true_eq];omega

theorem bit_lift {a d : ℕ} {i : ℤ} : bit (a <<< d) i ↔ bit a (i-d) := by
  simp only [bit,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  by_cases small : 0 ≤ i-d
  · rw [show i.toNat-d=(i-d).toNat by omega];simp only [small,show 0≤i by omega,
      show d≤i.toNat by omega, true_and]
  · simp only [small,false_and,iff_false];intro h;omega

theorem bit_read {a : ℕ} {i d : ℤ} (hi : 0 ≤ i) : bit (readAt a d) i ↔ bit a (i+d) := by
  unfold readAt
  split
  · rw [bit_lift,show i-((-d).toNat:ℤ)=i+d by omega]
  · simp only [bit,Nat.testBit_shiftRight,hi,show 0 ≤ i+d by omega,true_and]
    rw [show d.toNat+i.toNat=(i+d).toNat by omega]

private theorem folded {a : Pt → ℕ} {i : ℤ} (vs : List Pt) :
    bit (vs.foldr (fun d z => a d ||| z) 0) i ↔ ∃ d ∈ vs, bit (a d) i := by
  induction vs with
  | nil => simp
  | cons v vs ih => simp only [List.foldr_cons,bit_or,ih,List.mem_cons];simp

theorem bit_gather {f : Pt → ℕ} {i : ℤ} :
    bit (gather f) i ↔ ∃ d ∈ dirs, bit (f d) i := folded _

theorem bit_stretch {a k r : ℕ} {i : ℤ} :
    bit (stretch k a r) i ↔ ∃ x : ℤ, 0 ≤ x ∧ x < r ∧ bit a (i-(k:ℤ)*x) := by
  induction r generalizing i with
  | zero =>
    simp only [stretch, Nat.cast_zero,iff_false_intro bit_empty, false_iff]
    rintro ⟨x,b,t,_⟩;omega
  | succ r ih =>
    rw [stretch,bit_or,bit_lift,ih]
    constructor
    · rintro (h|⟨x,b,t,y⟩)
      · exact ⟨0,by omega,by omega,by simpa⟩
      refine ⟨x+1,by omega,by omega,?_⟩
      rw [Int.mul_add,Int.mul_one,Int.add_comm,←Int.sub_sub];exact y
    · rintro ⟨x,b,t,y⟩
      by_cases h : x=0
      · subst x;left;simpa using y
      right
      refine ⟨x-1,by omega,by omega,?_⟩
      rw [Int.mul_sub,Int.mul_one,show i-k-((k:ℤ)*x-k)=i-k*x by omega]
      exact y

theorem bit_spread {n k a : ℕ} {i : ℤ} :
    bit (spread n k a) i ↔ ∃ p, OnBoard n p ∧ bit a (i-(k:ℤ)*idx n p) := by
  unfold spread
  rw [bit_stretch]
  have eq (x y : ℤ) : i-((pitch n*k:ℕ):ℤ)*y-(k:ℤ)*x = i-(k:ℤ)*idx n (x,y) := by
    simp only [idx,Nat.cast_mul,Int.mul_add,←Int.mul_assoc,Int.mul_comm (pitch n:ℤ) (k:ℤ)]
    omega
  constructor
  · rintro ⟨y,y0,y1,u⟩
    obtain ⟨x,x0,x1,b⟩ := bit_stretch.mp u
    rw [eq] at b
    exact ⟨(x,y),⟨x0,x1,y0,y1⟩,b⟩
  · rintro ⟨⟨x,y⟩,⟨x0,x1,y0,y1⟩,b⟩
    exact ⟨y,y0,y1,bit_stretch.mpr ⟨x,x0,x1,by rw [eq]; exact b⟩⟩

#print axioms bit_spread
end KQKLab.Matrix
