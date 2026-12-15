import HXSlots
import HXBeam
import HXGeom
open OMA.S_oeis_a225551
open KCentral (Pt Far)
namespace KQKLab.Matrix

set_option maxHeartbeats 900000
theorem cOr {n a t : ℕ} {w q b : Pt} :
    cell n (a ||| t) w q b ↔ cell n a w q b ∨ cell n t w q b := bit_or
theorem cAnd {n a t : ℕ} {w q b : Pt} :
    cell n (a &&& t) w q b ↔ cell n a w q b ∧ cell n t w q b := bit_and
theorem cDiff {n a t : ℕ} {w q b : Pt} :
    cell n (diff a t) w q b ↔ cell n a w q b ∧ ¬cell n t w q b := bit_diff

theorem indexAdd (n : ℕ) (x d : Pt) (k : ℕ) :
    idx n (go x d k) = idx n x + k * idx n d := by
  simp only [idx,go,Int.mul_add,←Int.mul_assoc,Int.mul_comm (pitch n:ℤ) (k:ℤ)]
  omega

theorem hopBlack {n t : ℕ} {w q b : Pt} (on : Inside n w q b) (tight : Tight n t) :
    cell n (hop n (area n) t) w q b ↔ ∃ v, OnBoard n v ∧ KAdj b v ∧ cell n t w q v := by
  have e (d : Pt) : pos n w q b + (area n:ℤ) * idx n d = pos n w q (go b d 1) := by
    simp only [pos,indexAdd,Nat.cast_one,Int.one_mul,Int.mul_add];omega
  unfold cell hop
  rw [bit_gather]
  simp only [bit_read (pos_nonneg on),e]
  constructor
  · rintro ⟨d,dir,ok⟩
    have hit := tight w q _ (padded on.1) (padded on.2.1) (pad_step on.2.2 dir) ok
    exact ⟨_,hit.2.2,adj_iff.mpr ⟨d,dir,rfl⟩,ok⟩
  · rintro ⟨v,_,a,ok⟩
    obtain ⟨d,dir,rfl⟩ := adj_iff.mp a
    exact ⟨d,dir,ok⟩

theorem hopWhite {n t : ℕ} {w q b : Pt} (on : Inside n w q b) (tight : Tight n t) :
    cell n (hop n (top n) t) w q b ↔ ∃ v, OnBoard n v ∧ KAdj w v ∧ cell n t v q b := by
  have e (d : Pt) : pos n w q b + (top n:ℤ) * idx n d = pos n (go w d 1) q b := by
    simp only [pos,indexAdd,Nat.cast_one,Int.one_mul,Int.mul_add];omega
  unfold cell hop
  rw [bit_gather]
  simp only [bit_read (pos_nonneg on),e]
  constructor
  · rintro ⟨d,dir,ok⟩
    have hit := tight _ q b (pad_step on.1 dir) (padded on.2.1) (padded on.2.2) ok
    exact ⟨_,hit.1,adj_iff.mpr ⟨d,dir,rfl⟩,ok⟩
  · rintro ⟨v,_,a,ok⟩
    obtain ⟨d,dir,rfl⟩ := adj_iff.mp a
    exact ⟨d,dir,ok⟩

theorem sight {n a t : ℕ} {w q b : Pt} {blocked : Pt → Prop}
    (small : n ≤ 17) (on : Inside n w q b) (tight : Tight n t)
    (clear : ∀ u, pad n u → (cell n a w u b ↔ OnBoard n u ∧ ¬blocked u)) :
    cell n (light n a t) w q b ↔ ∃ u, OnBoard n u ∧ cell n t w u b ∧ Reach blocked q u := by
  have e (d : Pt) (k : ℕ) :
      pos n w q b + k * idx n d = pos n w (go q d k) b := by
    simp only [pos,indexAdd];omega
  have valid (u : Pt) (p : pad n u) (hit : cell n t w u b) : OnBoard n u :=
    (tight w u b (padded on.1) p (padded on.2.2) hit).2.1
  rw [← ray_iff small on.2.1 clear valid]
  unfold cell light ClearRay
  rw [bit_gather]
  simp only [bit_beam (pos_nonneg on),e]

#print axioms hopWhite
#print axioms hopBlack
#print axioms sight
end KQKLab.Matrix
