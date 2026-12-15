import KBase

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt)
namespace KQKLab.Push

def stride (x y : ℤ) := if x < y then x+1 else if y < x then x-1 else x
def chaseStep (w b : Pt) : Pt := (stride w.1 b.1,stride w.2 b.2)

private theorem motion (x y : ℤ) :
    (x < y ∧ stride x y=x+1) ∨ (y < x ∧ stride x y=x-1) ∨ (x=y ∧ stride x y=x) := by
  unfold stride;split_ifs <;> omega

theorem aim_on {n : ℕ} {w q b : Pt} (st : Start n w q b) :
    OnBoard n (chaseStep w b) ∧ KAdj w (chaseStep w b) := by
  have x := motion w.1 b.1
  have y := motion w.2 b.2
  have f := KCentral.farStart st
  have ow := st.1
  have ob := st.2.2.1
  unfold KCentral.Far at f
  simp only [chaseStep,OnBoard,KAdj,abs_le,ne_eq,Prod.ext_iff] at ow ob ⊢
  omega

private theorem outside {n : ℕ} {w q b : Pt} (st : Start n w q b)
    (line : DefenseLine q b) :
    ¬ ((w.1 < q.1 ∧ w.1 < b.1) ∨ (w.2 < q.2 ∧ w.2 < b.2) ∨
       (q.1 < w.1 ∧ b.1 < w.1) ∨ (q.2 < w.2 ∧ b.2 < w.2)) := by
  have ne := Ne.symm st.2.2.2.2.1
  intro h
  apply st.2.2.2.2.2.2.2
  rcases h with a|a|a
  · exact centre_attack_leftBelow line ne (.inl a)
  · exact centre_attack_leftBelow line ne (.inr a)
  · exact defense_attack_box line ne a

theorem hit_queen {n : ℕ} {w q b : Pt} (st : Start n w q b)
    (gap : 3≤|w.1-b.1| ∨ 3≤|w.2-b.2|) (hit : chaseStep w b=q) :
    2≤|w.1-b.1| ∧ 2≤|w.2-b.2| := by
  have x := motion w.1 b.1
  have y := motion w.2 b.2
  simp only [chaseStep,Prod.ext_iff] at hit
  simp only [abs_eq_max_neg] at gap ⊢
  by_contra bad
  have line : DefenseLine q b := by unfold DefenseLine;omega
  exact outside st line (by omega)

def Across (w q b : Pt) : Prop :=
  (q.2≤w.2 ∧ q.2<b.2) ∨ (w.2≤q.2 ∧ b.2<q.2)

theorem begin_across {n : ℕ} {w q b v : Pt} (st : Start n w q b)
    (gap : 3≤|w.1-b.1| ∨ 3≤|w.2-b.2|) (hit : chaseStep w b=q)
    (a : KAdj b v) (sv : Start n (w.1,q.2) q v) : Across (w.1,q.2) q v := by
  have d := (hit_queen st gap hit).1
  have x := motion w.1 b.1
  simp only [chaseStep,Prod.ext_iff] at hit
  simp only [abs_eq_max_neg] at d
  simp only [KAdj,abs_le] at a
  simp only [Across]
  by_contra bad
  exact outside sv (.inr (.inl (by omega))) (by dsimp;omega)

theorem keep_across {n : ℕ} {w q b v : Pt} (h : Across w q b)
    (a : KAdj b v) (sv : Start n (chaseStep w b) q v) : Across (chaseStep w b) q v := by
  have y := motion w.2 b.2
  simp only [KAdj,abs_le] at a
  simp only [Across,chaseStep] at h ⊢
  by_contra bad
  exact outside sv (.inr (.inl (by omega))) (by simp only [chaseStep];omega)

theorem no_hit {w q b : Pt} (h : Across w q b) : chaseStep w b≠q := by
  have y := motion w.2 b.2
  simp only [Across,chaseStep,ne_eq,Prod.ext_iff] at h ⊢
  omega

#print axioms aim_on
#print axioms hit_queen
#print axioms begin_across
#print axioms keep_across
#print axioms no_hit
end KQKLab.Push
