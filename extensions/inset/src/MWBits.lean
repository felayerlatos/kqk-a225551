import MWPlaySpec
/-! Semantics of the bit operations. No white move and no board geometry here. -/
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
namespace KQKLab.Tile
set_option maxHeartbeats 800000

theorem hit_or {m n : ℕ} {X : Pt} : lit (m ||| n) X ↔ lit m X ∨ lit n X := by
  simp [lit]
theorem hit_and {m n : ℕ} {X : Pt} : lit (m &&& n) X ↔ lit m X ∧ lit n X := by
  simp [lit]
@[simp] theorem hit_zero {X : Pt} : ¬lit 0 X := by simp [lit]
theorem hit_mark (X : Pt) : lit (mark X) X := by simp [lit,mark]
theorem hit_cover {base need : ℕ} {X : Pt} (s : covers base need = true) (n : lit need X) :
    lit base X := by
  have t : base &&& need = need := by simpa [covers] using s
  exact hit_and.mp (t.symm ▸ n : lit (base &&& need) X) |>.1

theorem hit_total {vs : List Pt} {f : Pt → ℕ} {X : Pt} :
    lit (total vs f) X ↔ ∃ v ∈ vs, lit (f v) X := by
  induction vs with
  | nil => simp [total]
  | cons v vs ih =>
    change lit (f v ||| total vs f) X ↔ _
    rw [hit_or,ih]
    simp

theorem hit_push {X v : Pt} {m : ℕ} (hx : Box 6 X) (hv : Box 1 v) :
    lit (push v m) X ↔ lit m (sub X v) := by
  unfold Box at hx hv
  have large : 17 + slot X ≥ (17+v.1+16*v.2).toNat := by unfold slot;omega
  have diff : 17 + slot X - (17+v.1+16*v.2).toNat = slot (sub X v) := by
    simp [slot];omega
  simp only [lit,push,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,large,decide_true,
    Bool.true_and,diff]

theorem in_rect {X : Pt} (h : Box 7 X) (m : lit rect X) : Box 4 X := by
  simp only [lit,rect,rowBits,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,slot] at m
  unfold Box at h ⊢
  omega

theorem from_dirs {d : Pt} (hd : d ∈ dirs) : KAdj O d := by
  simp [dirs] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold KAdj <;> decide
theorem adj_box {d : Pt} (hd : KAdj O d) : Box 1 d := by
  simp [KAdj,abs_le,Box] at hd ⊢;omega

@[simp] theorem small_ok {r : ℤ} {v : Pt} : small r v = true ↔ Box r v := by
  simp [small,Box]
@[simp] theorem wide_ok {u v : Pt} : wide u v = true ↔ Far u v := by
  simp [wide,small,Far];omega
@[simp] theorem next_ok {u v : Pt} : nextTo u v = true ↔ KAdj u v := by
  simp [nextTo,small,KAdj,abs_le,Prod.ext_iff];omega
@[simp] theorem ray_ok {p v : Pt} : ray p v = true ↔ DefenseLine p v := by
  simp [ray,DefenseLine];tauto

theorem off {p v : Pt} (h : ¬DefenseLine p v) : ray p v = false := by
  simp [← Bool.not_eq_true, h]
theorem away {v : Pt} {r : ℤ} (h : ¬Box r v) : small r v = false := by
  simp [← Bool.not_eq_true, h]

theorem hit_grow {m : ℕ} {Y : Pt} (bd : Box 5 Y) (z : lit (enlarge m) Y) :
    ∃ e, Box 1 e ∧ lit m (sub Y e) := by
  obtain ⟨e,mem,atY⟩ := hit_total.mp z
  have ev : Box 1 e := by
    rcases List.mem_cons.mp mem with rfl|h
    · simp [Box]
    exact adj_box (from_dirs h)
  exact ⟨e,ev,(hit_push (by unfold Box at bd ⊢;omega) ev).mp atY⟩

#print axioms hit_push
#print axioms in_rect
end KQKLab.Tile
