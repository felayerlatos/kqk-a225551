import GXFee

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest
set_option maxHeartbeats 1200000

private theorem sideCharge {c : ℤ} {V Q P : Pt}
    (mask : ¬Box 6 Q ∨ sm Q = -1) (h : firstSide c V Q = true)
    (like : LikeQ (sub Q V) P) : sideFee c V P = true := by
  have mark := neg_mark like
  have matchP := like.1
  have line := like.2.1 (-1,-1) (by simp [Box])
  simp only [sideFee,firstSide,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    ←Bool.not_eq_true,beq_iff_eq,bne_iff_ne,small_ok,ray_ok] at h ⊢
  simp [Match4,Box,Prod.ext_iff,sub,sm,DefenseLine] at h mask matchP line mark ⊢
  rcases h with (a|a)|a
  · left;left;omega
  · left;right;omega
  · right;omega

private theorem flipLike {p P : Pt} (like : LikeQ p P) :
    LikeQ (Launch.flip p) (Launch.flip P) := by
  refine ⟨?_,?_,like.2.2.2,like.2.2.1⟩
  · have m := like.1
    simp [Match4,Box,Prod.ext_iff,Launch.flip] at m ⊢;omega
  · intro d hd
    have h := like.2.1 (Launch.flip d) (by simp [Box] at hd ⊢;omega)
    simp [DefenseLine] at h ⊢;omega

private theorem firstCharge {c : ℤ} {V Q P : Pt} (lc : 0≤c) (hc : c≤1)
    (mask : ¬Box 6 Q ∨ sm Q = -1) (h : normal c V Q = true ∨ narrow c V Q = true)
    (like : LikeQ (sub Q V) P) : fee 1 c V P = true := by
  simp only [fee,show (1:ℕ) ≠ 0 by decide,if_false,if_true,Bool.or_eq_true]
  have mark := neg_mark like
  have matchP := like.1
  rcases h with regular|n
  · simp only [normal,Bool.or_eq_true] at regular
    rcases regular with (center|side)|other
    · left;left;left;left
      by_cases zero : c=0
      · simp [zero,Match4,Box,Prod.ext_iff,sub,sm] at center mark mask matchP ⊢
        omega
      · have one : c=1 := by omega
        simp [one] at center ⊢
        exact center.1
    · exact .inl (.inl (.inl (.inr (sideCharge mask side like))))
    · have rev : ¬Box 6 (Launch.flip Q) ∨ sm (Launch.flip Q) = -1 := by
        simp [Box,sm] at mask ⊢;omega
      exact .inl (.inl (.inr (sideCharge rev other (flipLike like))))
  · simp only [narrow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at n
    simp [Match4,Box,Prod.ext_iff,sub] at n mark matchP
    by_cases zero : c=0
    · left; right
      simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',←Bool.not_eq_true,
        small_ok,beq_iff_eq,Prod.ext_iff,Box]
      omega
    · right
      simp [Prod.ext_iff]
      omega

theorem charge {z : ℕ} {c : ℤ} {V Q P : Pt} (hz : z=1 ∨ z=2) (lc : 0≤c) (hc : c≤1)
    (a : park z c V Q = true) (like : LikeQ (sub Q V) P) : fee z c V P = true := by
  simp only [park,Bool.and_eq_true] at a
  have h := a.2
  rcases hz with rfl|rfl
  · simp only [if_true,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
      ←Bool.not_eq_true,small_ok,beq_iff_eq] at h
    exact firstCharge lc hc h.1 h.2 like
  · change second V Q = true at h
    change second V (plus V P) = true
    simp only [second,Bool.or_eq_true] at h
    rcases h with (mid|extra)|extra
    · simp only [second,Bool.or_eq_true];exact .inl (.inl mid)
    all_goals
      have smallP : Box 4 (sub Q V) := by
        simp only [secondSide,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Prod.ext_iff] at extra
        simp [Box];omega
      have eq : plus V P = Q := by rw [←near_same like.1 smallP];simp [plus]
      rw [eq]
    · simp only [second,Bool.or_eq_true]
      exact .inl (.inr extra)
    · simp only [second,Bool.or_eq_true]
      exact .inr extra

#print axioms charge
end KQKLab.Crest
