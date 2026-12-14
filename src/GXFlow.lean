import GXHold
import PXSpine
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest

set_option maxHeartbeats 650000

/-- A bounded detour may be proved directly from its continuations. We must
return to the ordinary parity sheets no later than height nine. -/
def chain (M : Pack) : ℕ → Policy
  | 0 => fun _ _ _ _ => False
  | d+1 => fun h X w q =>
    h ≤ 8 ∧ Box 8 (sub X w) ∧
    ∀ u p, Act w q u p → Pass w q p →
      Escape (Entry M (chain M d)) (h+1) (plus X (sub u w)) u p

def detour (M : Pack) : Policy := fun h X w q => chain M (9-h).toNat h X w q
abbrev defend (M : Pack) := Entry M (detour M)

theorem path_iff {M : Pack} {h : ℤ} {X w q : Pt} : detour M h X w q ↔
    h ≤ 8 ∧ Box 8 (sub X w) ∧
    ∀ u p, Act w q u p → Pass w q p →
      Escape (defend M) (h+1) (plus X (sub u w)) u p := by
  by_cases b : h ≤ 8
  · unfold detour
    rw [show (9-h).toNat=(9-(h+1)).toNat+1 by omega,chain]
    rfl
  · unfold detour
    rw [show (9-h).toNat=0 by omega,chain]
    simp [b]

theorem path {M : Pack} {h : ℤ} {X w q : Pt} (small : h ≤ 8) (b : Box 8 (sub X w))
    (step : ∀ u p, Act w q u p → Pass w q p →
      Escape (defend M) (h+1) (plus X (sub u w)) u p) : defend M h X w q :=
  .inr (path_iff.mpr ⟨small,b,step⟩)

theorem banks (M : Pack) : Support M (detour M) := by
  constructor
  · intro h X w q ok
    have t := (path_iff.mp ok).2.1
    unfold Box at t ⊢;omega
  · intro h X w q u p ok
    exact (path_iff.mp ok).2.2 u p

theorem stable {M : Pack} (ok : Grid M) (f : Fence M)
    {n s k : ℕ} {w q b : Pt} {h : ℤ}
    (big : 8 ≤ s ∧ 2*s ≤ n ∧ n ≤ 2*s+1) (st : Start n w q b)
    (clock : h+k+2*(s:ℤ)+2=2*(n:ℤ)) (here : Play.At (defend M) s h w q b)
    (zone : Box 10 (sub (Play.sum s w b) (sub w b))) : ¬Win n k w q b := by
  refine guarded ok f (banks M) ?_ big st clock here zone
  intro h X w q a
  exact ⟨(path_iff.mp a).1,(path_iff.mp a).2.1⟩

theorem ground {M : Pack} {h : ℤ} {Y u p : Pt} (hi : 3 ≤ h)
    (a : Escape (Ridge.Active (M (tint h))) h Y u p) : Escape (defend M) h Y u p := by
  obtain ⟨d,k,f,t|⟨g,body⟩⟩ := a
  · exact ⟨d,k,f,.inl t⟩
  exact ⟨d,k,f,.inr ⟨g,.inl ⟨hi,body⟩⟩⟩

theorem openLow {M : Pack} {Y u p P : Pt}
    (like : LikeQ p P) (pay : sees (M .odd) true (snap 5 u) P Y = true) :
    Escape (defend M) 3 Y u p := by
  simp only [sees,Bool.and_eq_true,small_ok] at pay
  apply ground (by decide)
  exact Ridge.grantLow (offer_zero (m:=M .odd) (low:=true) like pay.1 pay.2)

theorem openHigh {M : Pack} {h : ℤ} {Y T u p P : Pt}
    (like : LikeQ p P) (hi : 4 ≤ h) (shift : Box (h-4) (sub Y T))
    (pay : sees (M (tint h)) false (snap 5 u) P T = true) :
    Escape (defend M) h Y u p := by
  simp only [sees,Bool.and_eq_true,small_ok] at pay
  apply ground (by omega)
  apply Ridge.grantHigh (offer_zero (m:=M (tint h)) (low:=false) like pay.1 pay.2) hi
  simpa using shift

#print axioms stable
end KQKLab.Crest
