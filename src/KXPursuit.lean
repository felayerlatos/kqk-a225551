import JXRail
import JXMarch
import KXTrack
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

/-! Indefinite king pursuit, with at most one lost horizontal tempo.
Only ring-two positions require a terminal table, at any board size. -/
open KCentral (depth)
set_option maxHeartbeats 1400000

def Ahead (n : ℕ) (z : ℤ) (w b : Pt) : Prop :=
  (w.1+2≤b.1 → z≤w.1) ∧ (b.1+2≤w.1 → w.1+z<n) ∧
  (w.2+2≤b.2 → z≤w.2) ∧ (b.2+2≤w.2 → w.2+z<n)

theorem age {n p : ℕ} {o w q b : Pt} {h : ℤ}
    (origin : depth n p o) (ch : Chain h (sub w o) (sub q o) (sub b o)) :
    Ahead n ((p:ℤ)+h-1) w b := by
  have x : Trail h (w.1-o.1) (b.1-o.1) ∨ Trail (h-1) (w.1-o.1) (b.1-o.1) :=
    ch.2.imp_right And.left
  have y := ch.1
  simp only [depth,Trail,Ahead] at x y origin ⊢;omega

theorem aiming {n k : ℕ} {w q b : Pt} {z : ℤ} (hn : 18≤n) (st : Start n w q b)
    (box : Box 2 (sub w b)) (cc : Ahead n z w b)
    (budget : price ((n:ℤ)-3-z)≤k) : Win n k w q b := by
  have far := KCentral.farStart st
  simp only [Ahead,price,Box] at cc budget box
  rcases far with r|l|u|d
  · exact outward hn st box .r (by simp only [project];omega)
      (by simp only [price,dist];omega)
  · exact outward hn st box .l (by simp only [project];omega)
      (by simp only [price,dist];omega)
  · exact outward hn st box .u (by simp only [project];omega)
      (by simp only [price,dist];omega)
  · exact outward hn st box .d (by simp only [project];omega)
      (by simp only [price,dist];omega)

def Landing (n j : ℕ) (o q : Pt) : Prop :=
  ∀ (i : ℕ) (h : ℤ) (w b : Pt), 0≤h → (i:ℤ)+h=j →
    Start n w q b → Box 2 (sub w b) → Chain h (sub w o) (sub q o) (sub b o) → Win n i w q b

theorem pursuit {n j p : ℕ} {o q b : Pt} (hn : 18≤n) (st : Start n o q b)
    (origin : depth n p o) (pay : (n:ℤ)-1-p+6≤j)
    (land : Landing n j o q) : Win n j o q b := by
  suffices ∀ (i : ℕ) (h : ℤ) (w b : Pt), 0≤h → (i:ℤ)+h=j →
      Start n w q b → Chain h (sub w o) (sub q o) (sub b o) → Win n i w q b by
    exact this j 0 o b (by decide) (by simp) st (by simp [Chain,Trail])
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro h w v ge clock s hist
    by_cases box : Box 2 (sub w v)
    · exact land i h w v ge clock s box hist
    have gap : 3 ≤ |w.1-v.1| ∨ 3 ≤ |w.2-v.2| := by
      simp only [Box,abs_eq_max_neg] at box ⊢;omega
    have cash : 8≤i ∧ |w.1-v.1|+3≤(i:ℤ) ∧ |w.2-v.2|+3≤(i:ℤ) := by
      have xy := age origin hist
      have ob := s.2.2.1
      simp only [Ahead,OnBoard,abs_eq_max_neg] at xy ob gap ⊢;omega
    obtain ⟨u,bd,adj,free,step⟩ := track_step s gap ge hist
    cases i with
    | zero => omega
    | succ k =>
      apply march hn s gap bd adj free (by omega)
      · rintro ⟨dist,lip⟩
        exact edge3 hn s (by simp only [Box,abs_le] at dist ⊢;omega) lip cash.1
      intro t move st'
      exact ih k (by omega) (h+1) u t (by omega) (by omega)
        st' (step t move.2.1 st')

theorem nearer {n k : ℕ} {w q b : Pt} (hn : 18≤n) (st : Start n w q b)
    (box : Box 2 (sub w b)) (base : 14≤k)
    (enough : 2*((n-1)/2 : ℕ)+6≤k) : Win n k w q b := by
  by_cases h : 2*b.1≤(n:ℤ)-1
  · exact broad hn st box .l base (by simp only [dist];omega)
  exact broad hn st box .r base (by simp only [dist];omega)

/-- Sanity bound not using any central clock optimization. -/
theorem coarse {n : ℕ} {o q b : Pt} (hn : 18≤n) (st : Start n o q b) :
    Win n (2*n-3-n/2+5) o q b := by
  have room : depth n 0 o := by
    have a := st.1;simp only [depth,Nat.cast_zero,OnBoard] at a ⊢;omega
  apply pursuit hn st room (by omega)
  intro i h w v ge cost s box hist
  by_cases enough : 2*((n-1)/2 : ℕ)+6≤i
  · exact nearer hn s box (by omega) enough
  exact aiming hn s box (age room hist) (by simp only [price,Nat.cast_zero];omega)

#print axioms pursuit
#print axioms coarse
end KQKLab.Push
