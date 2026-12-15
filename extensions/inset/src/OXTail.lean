import GXPay
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch KQKLab.Crest
namespace KQKLab.Inner

/-! Long queen moves are unbounded. Above twice the radius of the
starting queen plus 16, all four line coordinates are either unchanged
or too far to hit the checking window. This remains true after shifting
by two king moves; in particular a clipped ray is not a sampled ray. -/
set_option maxHeartbeats 2400000

def Twin (p P : Pt) : Prop :=
  ∀ z, Box 2 z → LikeQ (sub p z) (sub P z) ∧
    ∀ b, Box 2 b → (DefenseLine (sub p z) b ↔ DefenseLine (sub P z) b)

theorem twin_self (p : Pt) : Twin p p :=
  fun _ _ => ⟨likeSelf _, fun _ _ => Iff.rfl⟩

theorem twin_zero {p P : Pt} (a : Twin p P) :
    LikeQ p P ∧ ∀ b, Box 2 b → (DefenseLine p b ↔ DefenseLine P b) := by
  simpa [sub,O] using a O (by simp [Box])

def tip (q a : Pt) (i : ℕ) : Pt := (q.1+i*a.1,q.2+i*a.2)
def limit (q : Pt) : ℕ := 2 * max q.1.natAbs q.2.natAbs + 16

private def Fixed (x y : ℤ) : Prop := x=y ∨ (8<x ∧ 8<y) ∨ (x< -8 ∧ y< -8)

private theorem fixed_eq {x y v : ℤ} (h : Fixed x y) (lo : -8≤v) (hi : v≤8) :
    x=v ↔ y=v := by unfold Fixed at h;omega

private theorem recover {p P : Pt} (g : ¬Box 8 p) (G : ¬Box 8 P)
    (x : Fixed p.1 P.1) (y : Fixed p.2 P.2)
    (s : Fixed (p.1+p.2) (P.1+P.2)) (d : Fixed (p.1-p.2) (P.1-P.2)) :
    Twin p P := by
  intro z hz
  unfold Box at hz
  have rayEq (b : Pt) (hb : Box 2 b) : DefenseLine (sub p z) b ↔ DefenseLine (sub P z) b := by
    unfold Box at hb
    have a := fixed_eq (v:=b.1+z.1) x (by omega) (by omega)
    have c := fixed_eq (v:=b.2+z.2) y (by omega) (by omega)
    have e := fixed_eq (v:=b.1+b.2+z.1+z.2) s (by omega) (by omega)
    have f := fixed_eq (v:=b.1-b.2+z.1-z.2) d (by omega) (by omega)
    simp only [DefenseLine]; omega
  refine ⟨⟨.inr ⟨?_,?_⟩,?_,?_,?_⟩,rayEq⟩
  · simp only [Box] at g ⊢; omega
  · simp only [Box] at G ⊢; omega
  · intro b hb;exact rayEq b (by unfold Box at hb ⊢;omega)
  · have := fixed_eq (v:=1+z.1) x (by omega) (by omega)
    simp only;omega
  · have := fixed_eq (v:=1+z.2) y (by omega) (by omega)
    simp only;omega

theorem farEnd {q a : Pt} {t k : ℕ} (dir : a∈OMA.S_oeis_a225551.dirs)
    (cut : t=limit q) (le : t≤k) : Twin (tip q a k) (tip q a t) := by
  have bound : 2*q.1+16≤(t:ℤ) ∧ -2*q.1+16≤(t:ℤ) ∧
      2*q.2+16≤(t:ℤ) ∧ -2*q.2+16≤(t:ℤ) := by unfold limit at cut;omega
  clear cut
  simp only [OMA.S_oeis_a225551.dirs,List.mem_cons,List.not_mem_nil,or_false] at dir
  rcases dir with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    apply recover <;> simp [Box,Fixed,tip] <;> omega

#print axioms farEnd
end KQKLab.Inner
