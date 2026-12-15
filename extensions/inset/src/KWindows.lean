import KBase
-- Seats and stripEscape from KWindows; adjFlip from KCore.
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
namespace KCentral

def Seats (b q : Pt) (A : Pt → Prop) :=
  ∃ u v, KAdj b u ∧ KAdj u v ∧ A u ∧ A v ∧ ¬DefenseLine q u ∧ ¬DefenseLine q v

theorem Seats.map {b q b' q' : Pt} {A A' : Pt → Prop} (m : Seats b q A)
    (f : Pt → Pt) (fb : f b=b') (fa : ∀ x, A x → A' (f x))
    (ad : ∀ x y, KAdj x y → KAdj (f x) (f y))
    (safe : ∀ x, ¬DefenseLine q x → ¬DefenseLine q' (f x)) : Seats b' q' A' := by
  obtain ⟨u,v,i,j,a,c,d,e⟩ := m
  exact ⟨f u,f v,fb ▸ ad _ _ i,ad _ _ j,fa u a,fa v c,safe _ d,safe _ e⟩

def headroom (p : Pt) := -2 ≤ p.1 ∧ p.1 ≤ 1 ∧ -2 ≤ p.2 ∧ p.2 ≤ 2 ∧ 0 ≤ sm p
def strip (p : Pt) := -1 ≤ p.1 ∧ p.1 ≤ 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 2
def corner (p : Pt) := -2 ≤ p.1 ∧ p.1 ≤ 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2

theorem block {q : Pt} {A : Pt → Prop} (no : ¬Seats (0,0) q A)
    (u v : Pt) (ok : KAdj (0,0) u ∧ KAdj u v ∧ A u ∧ A v) :
    DefenseLine q u ∨ DefenseLine q v := by
  by_contra h
  exact no ⟨u,v,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2,fun e => h (.inl e),fun e => h (.inr e)⟩
set_option maxHeartbeats 3000000

theorem stripEscape (q : Pt) (ne : q ≠ (0,0)) :
    KAdj (0,0) q ∨ Seats (0,0) q strip := by
  by_contra h
  have no : ¬Seats (0,0) q strip := fun a => h (.inr (a))
  have b0 := block no (0, 1) (-1, 2) (by simp [strip,KAdj,abs_le,Prod.ext_iff])
  have b1 := block no (0, -1) (0, 0) (by simp [strip,KAdj,abs_le,Prod.ext_iff])
  have b2 := block no (-1, 0) (-1, 1) (by simp [strip,KAdj,abs_le,Prod.ext_iff])
  have b3 := block no (-1, -1) (-1, 0) (by simp [strip,KAdj,abs_le,Prod.ext_iff])
  have b4 := block no (-1, -1) (0, 0) (by simp [strip,KAdj,abs_le,Prod.ext_iff])
  have b5 := block no (-1, 1) (0, 2) (by simp [strip,KAdj,abs_le,Prod.ext_iff])
  have b6 := block no (0, 1) (0, 0) (by simp [strip,KAdj,abs_le,Prod.ext_iff])
  simp only [not_or] at h
  simp [DefenseLine, KAdj, abs_le,Prod.ext_iff] at ne h b0 b1 b2 b3 b4 b5 b6
  omega

theorem adjFlip {p u : Pt} (h : KAdj p u) : KAdj u p := by
  simp [KAdj,abs_le,Prod.ext_iff] at h ⊢; omega
end KCentral
