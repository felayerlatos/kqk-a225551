import HXBits
open OMA.S_oeis_a225551
open KCentral (Pt Far)
namespace KQKLab.Matrix

set_option maxHeartbeats 900000

theorem padded {n : ℕ} {p : Pt} (a : OnBoard n p) : pad n p := by
  unfold OnBoard at a; unfold pad;omega

theorem idx_nonneg {n : ℕ} {p : Pt} (a : OnBoard n p) : 0 ≤ idx n p :=
  Int.add_nonneg a.1 (Int.mul_nonneg (by omega) a.2.2.1)

theorem pos_nonneg {n : ℕ} {w q b : Pt} (a : Inside n w q b) :
    0 ≤ pos n w q b :=
  Int.add_nonneg
    (Int.add_nonneg (idx_nonneg a.2.1) (Int.mul_nonneg (by omega) (idx_nonneg a.2.2)))
    (Int.mul_nonneg (by omega) (idx_nonneg a.1))

private theorem radix {r x y a b : ℤ} (lo : -r < x-y) (hi : x-y < r)
    (e : x+r*a=y+r*b) : x=y ∧ a=b := by
  have h : 0 ≤ r := by omega
  have neq : a=b := by
    by_contra bad
    rcases (show a+1≤b ∨ b+1≤a by omega) with lt|gt
    · have t := Int.mul_le_mul_of_nonneg_left lt h
      rw [Int.mul_add,Int.mul_one] at t;omega
    · have t := Int.mul_le_mul_of_nonneg_left gt h
      rw [Int.mul_add,Int.mul_one] at t;omega
  subst b;omega

private theorem separation {n : ℕ} {p q : Pt} (a : pad n p) (b : OnBoard n q) :
    -(area n:ℤ) < idx n p - idx n q ∧ idx n p - idx n q < (area n:ℤ) := by
  have h : 0 ≤ (pitch n:ℤ) := by omega
  unfold pad at a;unfold OnBoard at b
  have lo := Int.mul_le_mul_of_nonneg_left (show -(n:ℤ) ≤ p.2-q.2 by omega) h
  have hi := Int.mul_le_mul_of_nonneg_left (show p.2-q.2 ≤ (n:ℤ) by omega) h
  have eq : (area n:ℤ) = (pitch n:ℤ)*n+(pitch n:ℤ) := by
    unfold area
    rw [Nat.cast_mul, show (pitch n:ℤ)=(n:ℤ)+1 by simp [pitch]]
    rw [Int.mul_add,Int.mul_one]
  rw [Int.mul_sub,Int.mul_neg] at lo
  rw [Int.mul_sub] at hi
  have : (pitch n:ℤ)=n+1 := by simp [pitch]
  unfold idx;omega

private theorem recover {n : ℕ} {p q : Pt} (a : pad n p) (b : OnBoard n q)
    (e : idx n p = idx n q) : p=q := by
  have : (pitch n:ℤ)=n+1 := by simp [pitch]
  unfold pad at a;unfold OnBoard at b
  unfold idx at e
  have r := radix (by omega) (by omega) e
  exact Prod.ext r.1 r.2

private theorem unpack (n : ℕ) (w q b : Pt) :
    pos n w q b = idx n q+(area n:ℤ)*(idx n b+(area n:ℤ)*idx n w) := by
  unfold pos top
  rw [Nat.cast_mul (area n) (area n),Int.mul_add,←Int.mul_assoc,Int.add_assoc]

/-- An arbitrary one-square overflow cannot alias a real square of the
same or the next piece. No coordinate is read modulo the board. -/
theorem separate {n : ℕ} {w q b W Q B : Pt}
    (pw : pad n w) (pq : pad n q) (pb : pad n b)
    (ow : OnBoard n W) (oq : OnBoard n Q) (ob : OnBoard n B)
    (e : pos n w q b = pos n W Q B) : w=W ∧ q=Q ∧ b=B := by
  rw [unpack,unpack] at e
  obtain ⟨qe,r⟩ := radix (separation pq oq).1 (separation pq oq).2 e
  obtain ⟨be,we⟩ := radix (separation pb ob).1 (separation pb ob).2 r
  exact ⟨recover pw ow we, recover pq oq qe, recover pb ob be⟩

theorem field_spec {n : ℕ} {w q b : Pt} (pw : pad n w) (pq : pad n q) (pb : pad n b) :
    cell n (field n) w q b ↔ Inside n w q b := by
  unfold field cell
  simp only [bit_spread,bit_unit]
  constructor
  · rintro ⟨W,ow,B,ob,Q,oq,hit⟩
    have eq : pos n w q b = pos n W Q B := by
      simp only [Nat.cast_one,Int.one_mul] at hit
      unfold pos at hit ⊢;omega
    obtain ⟨rfl,rfl,rfl⟩ := separate pw pq pb ow oq ob eq
    exact ⟨ow,oq,ob⟩
  · rintro ⟨ow,oq,ob⟩
    refine ⟨w,ow,b,ob,q,oq,?_⟩
    simp only [pos,Nat.cast_one,Int.one_mul];omega

theorem wq_spec {n : ℕ} {w q b : Pt} (pw : pad n w) (pq : pad n q) (pb : pad n b) :
    cell n (sameWQ n) w q b ↔ Inside n w q b ∧ w=q := by
  unfold sameWQ cell
  simp only [bit_spread,bit_unit,Nat.cast_add,Nat.cast_one,Int.add_mul,Int.one_mul]
  constructor
  · rintro ⟨W,ow,B,ob,hit⟩
    have eq : pos n w q b = pos n W W B := by unfold pos at hit ⊢;omega
    obtain ⟨rfl,rfl,rfl⟩ := separate pw pq pb ow ow ob eq
    exact ⟨⟨ow,ow,ob⟩,rfl⟩
  · rintro ⟨⟨ow,_,ob⟩,rfl⟩
    refine ⟨_,ow,b,ob,?_⟩
    unfold pos;omega

theorem qb_spec {n : ℕ} {w q b : Pt} (pw : pad n w) (pq : pad n q) (pb : pad n b) :
    cell n (sameQB n) w q b ↔ Inside n w q b ∧ q=b := by
  unfold sameQB cell
  simp only [bit_spread,bit_unit,Nat.cast_add,Nat.cast_one,Int.add_mul,Int.one_mul]
  constructor
  · rintro ⟨W,ow,B,ob,hit⟩
    have eq : pos n w q b = pos n W B B := by unfold pos at hit ⊢;omega
    obtain ⟨rfl,rfl,rfl⟩ := separate pw pq pb ow ob ob eq
    exact ⟨⟨ow,ob,ob⟩,rfl⟩
  · rintro ⟨⟨ow,oq,_⟩,rfl⟩
    refine ⟨w,ow,_,oq,?_⟩
    unfold pos;omega

theorem bw_spec {n : ℕ} {w q b : Pt} (pw : pad n w) (pq : pad n q) (pb : pad n b) :
    cell n (sameBW n) w q b ↔ Inside n w q b ∧ b=w := by
  unfold sameBW cell
  simp only [bit_spread,bit_unit,Nat.cast_add,Nat.cast_one,Int.add_mul,Int.one_mul]
  constructor
  · rintro ⟨W,ow,Q,oq,hit⟩
    have eq : pos n w q b = pos n W Q W := by unfold pos at hit ⊢;omega
    obtain ⟨rfl,rfl,rfl⟩ := separate pw pq pb ow oq ow eq
    exact ⟨⟨ow,oq,ow⟩,rfl⟩
  · rintro ⟨⟨ow,oq,_⟩,rfl⟩
    refine ⟨_,ow,q,oq,?_⟩
    unfold pos;omega

#print axioms separate
#print axioms field_spec
end KQKLab.Matrix
