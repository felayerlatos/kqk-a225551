import GXCamp
import GXVisit
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

open KQKLab.Play
open KCentral (depth)

theorem atHome {s : ℕ} {a : ℤ} {U V : Pt} (hs : 8 ≤ s) (ha : 0 ≤ a)
    (x : U.1 ≤ a) (y : U.2 ≤ a) (lo : -2 ≤ sm U) (hi : sm U ≤ -1)
    (far : Far (sub U V) O) (ne : sub U V ≠ sub (homeQ s) V)
    (whereB : (a%2=0 ∧ V=(1,1)) ∨ (a%2=1 ∧ V=(0,1))) :
    Escape (defend sheets) (a+2) (plus U V) (sub U V) (sub (homeQ s) V) := by
  by_cases zero : a=0
  · subst a
    have v := (whereB.resolve_right (by simp)).2
    subst V;exact firstTwo hs x y lo hi
  have free : ¬DefenseLine (sub (homeQ s) V) O := by
    simp [Prod.ext_iff] at whereB
    simp [DefenseLine];omega
  have remote : ¬Box 4 (sub (homeQ s) V) := by
    simp [Prod.ext_iff] at whereB
    simp [Box];omega
  have nz : sub (homeQ s) V ≠ O := fun e => free (by rw [e];left;rfl)
  obtain ⟨P,mem,like⟩ := queen_rep nz
  have outside : ¬Box 4 P := by rcases like.1 with rfl|e;exact remote;exact e.2
  have pass : fee 0 (a%2) V P = true := by
    simp only [fee,if_true,away outside,Bool.not_false,Bool.true_and,Bool.or_eq_true,
      Bool.and_eq_true,beq_iff_eq]
    exact whereB
  have box : Box 3 V := by rcases whereB with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [Box]
  have t := toSheet (z:=0) (a:=a) (by decide) (by omega) x y lo hi far free ne box
    like mem pass (by simp)
  simpa using t

theorem cross {s m z : ℕ} {W q b : Pt}
    (hs : 8 ≤ s) (hz : z ≤ 2) (h : Camp s m z q b)
    (x : W.1 ≤ ((m+1:ℕ):ℤ)) (y : W.2 ≤ ((m+1:ℕ):ℤ))
    (l : 2*(s:ℤ)-2 ≤ sm W) (r : sm W ≤ 2*(s:ℤ)-1)
    (far : Far W b) (ne : W ≠ q) (enough : 0 ≤ (m:ℤ)+1-s+z) :
    Escape (defend sheets) ((m:ℤ)+1-s+z+2) (sum s W b) (sub W b) (sub q b) := by
  let a := (m:ℤ)+1-s
  let U := rel s W
  let V := rel s b
  have lo : -2 ≤ sm U := by simp [U,sm] at l ⊢;omega
  have hi : sm U ≤ -1 := by simp [U,sm] at r ⊢;omega
  have i : U.1 ≤ a := by simp [U,a];omega
  have j : U.2 ≤ a := by simp [U,a];omega
  have f : Far (sub U V) O := by simp [U,V,Far] at far ⊢;omega
  have e : sub U V ≠ sub (rel s q) V := by simp [U,V,sub,Prod.ext_iff] at ne ⊢;omega
  have e1 : plus U V = sum s W b := by simp [U,V,plus,sum,Prod.ext_iff];omega
  have e2 : sub U V = sub W b := by simp [U,V,sub]
  have e3 : sub (rel s q) V = sub q b := by simp [V,sub]
  rw [←e1,←e2,←e3]
  rcases h with ⟨rfl,rfl,d⟩|⟨pos,parked,_⟩
  · have eq : rel s (home s)=homeQ s := by simp [Prod.ext_iff];omega
    rw [eq] at e ⊢
    have v : (a%2=0 ∧ V=(1,1)) ∨ (a%2=1 ∧ V=(0,1)) := by
      change anchor m (a%2) V at d
      rcases d with h|h|⟨t,_⟩|⟨t,_⟩
      · exact .inl h
      · exact .inr h
      · omega
      · omega
    simp only [Nat.cast_zero,add_zero]
    exact atHome (a:=a) hs (by unfold a;omega) i j lo hi f e v
  exact visit (by omega) i j lo hi f e parked

theorem stopHere (ok : Grid sheets) (fence : Fence sheets)
    {n s k : ℕ} {W Q b : Pt} {h : ℤ} (big : 8 ≤ s ∧ 2*s ≤ n ∧ n ≤ 2*s+1)
    (box : Box 3 (rel s b))
    (clk : h+k+2*(s:ℤ)+2=2*(n:ℤ))
    (esc : Escape (defend sheets) h (sum s W b) (sub W b) (sub Q b))
    (all : ∀ u, BMove n W Q b u → u ≠ Q ∧ Start n W Q u ∧ Win n k W Q u) : False := by
  have inner : depth n 1 b := by simp [depth,Box] at box ⊢;omega
  obtain ⟨u,legal,res⟩ := transport inner esc
  obtain ⟨nc,st,win⟩ := all u legal
  apply stable ok fence big st clk (res.resolve_left nc) _ win
  have step := legal.2.1
  simp [Box,KAdj,abs_le,sum] at box step ⊢;omega

#print axioms cross
#print axioms stopHere
end KQKLab.Crest
