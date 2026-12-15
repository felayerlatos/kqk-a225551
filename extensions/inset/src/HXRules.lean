import HXMotion
open OMA.S_oeis_a225551
open KCentral (Pt Far)
namespace KQKLab.Matrix

set_option maxHeartbeats 800000

theorem free_ok {n : ℕ} {w q b : Pt} (a : pad n w) (d : pad n q) (c : pad n b) :
    cell n (free n) w q b ↔ Inside n w q b ∧ w≠q := by
  rw [free,cDiff,field_spec a d c,wq_spec a d c];tauto

theorem space_ok {n : ℕ} {w q b : Pt} (a : pad n w) (d : pad n q) (c : pad n b) :
    cell n (space n) w q b ↔ Inside n w q b ∧ w≠q ∧ q≠b := by
  rw [space,cDiff,free_ok a d c,qb_spec a d c];tauto

theorem tight_post (n : ℕ) : Tight n (post n) := by
  intro w q b a d c t
  exact ((space_ok a d c).mp (cDiff.mp t).1).1

theorem tight_reply (n : ℕ) : Tight n (reply n) := by
  intro w q b a d c t
  rcases cOr.mp t with good|eat
  · exact tight_post n w q b a d c (cDiff.mp good).1
  · exact ((qb_spec a d c).mp (cAnd.mp (cDiff.mp eat).1).1).1

theorem tight_finish (n a : ℕ) : Tight n (finish n a) := by
  intro w q b x y z t
  exact tight_post n w q b x y z (cAnd.mp (cDiff.mp t).1).1

theorem threat {n : ℕ} {w q b : Pt} (small : n ≤ 17) (on : Inside n w q b) :
    cell n (check n) w q b ↔ Attacked w q b := by
  have tight : Tight n (sameQB n) := fun _ _ _ a d c v => ((qb_spec a d c).mp v).1
  have clear (u : Pt) (p : pad n u) :
      cell n (free n) w u b ↔ OnBoard n u ∧ ¬u=w := by
    rw [free_ok (padded on.1) p (padded on.2.2)]
    simp [Inside,on.1,on.2.2,ne_comm]
  rw [check,sight (blocked:=fun u => u=w) small on tight clear]
  constructor
  · rintro ⟨u,h,hit,line⟩
    have eq := ((qb_spec (padded on.1) (padded h) (padded on.2.2)).mp hit).2
    subst u;exact line
  intro attack
  refine ⟨b,on.2.2,?_,attack⟩
  exact (qb_spec (padded on.1) (padded on.2.2) (padded on.2.2)).mpr ⟨⟨on.1,on.2.2,on.2.2⟩,rfl⟩

theorem touch {n : ℕ} {w q b : Pt} (on : Inside n w q b) :
    cell n (clash n) w q b ↔ b=w ∨ KAdj b w := by
  have tight : Tight n (sameBW n) := fun _ _ _ a d c v => ((bw_spec a d c).mp v).1
  have spec := bw_spec (padded on.1) (padded on.2.1) (padded on.2.2)
  rw [clash,cOr,spec,hopBlack on tight]
  constructor
  · rintro (a|⟨v,h,step,hit⟩)
    · exact .inl a.2
    have eq := ((bw_spec (padded on.1) (padded on.2.1) (padded h)).mp hit).2
    subst v;exact .inr step
  rintro (a|a)
  · exact .inl ⟨on,a⟩
  · refine .inr ⟨w,on.1,a,?_⟩
    exact (bw_spec (padded on.1) (padded on.2.1) (padded on.1)).mpr ⟨⟨on.1,on.2.1,on.1⟩,rfl⟩

def Good (w q b : Pt) := w≠q ∧ q≠b ∧ b≠w ∧ ¬KAdj b w

theorem post_ok {n : ℕ} {w q b : Pt} (on : Inside n w q b) :
    cell n (post n) w q b ↔ Good w q b := by
  rw [post,cDiff,space_ok (padded on.1) (padded on.2.1) (padded on.2.2),touch on]
  unfold Good;tauto

theorem start_ok {n : ℕ} {w q b : Pt} (small : n ≤ 17) (on : Inside n w q b) :
    cell n (start n) w q b ↔ Start n w q b := by
  rw [start,cDiff,post_ok on,threat small on]
  have turn : KAdj w b ↔ KAdj b w := by simp [KAdj,abs_le,Prod.ext_iff];omega
  simp only [Good,Start,on.1,on.2.1,on.2.2,turn,ne_comm (a:=w) (b:=b)]
  tauto

theorem reply_ok {n : ℕ} {w q b : Pt} (small : n ≤ 17) (on : Inside n w q b)
    (ne : w≠q) : cell n (reply n) w q b ↔ b≠w ∧ ¬KAdj b w ∧ (b=q ∨ ¬Attacked w q b) := by
  rw [reply,cOr,start,cDiff,post_ok on,threat small on,take,cDiff,cAnd,touch on,
    free_ok (padded on.1) (padded on.2.1) (padded on.2.2),
    qb_spec (padded on.1) (padded on.2.1) (padded on.2.2)]
  simp only [Good,ne_eq]
  by_cases eq : b=q
  · have : q=b := eq.symm;tauto
  have : q≠b := Ne.symm eq
  tauto

theorem b_step {n : ℕ} {w q b : Pt} (small : n ≤ 17) (on : Inside n w q b)
    (ne : w≠q) (v : Pt) :
    (OnBoard n v ∧ KAdj b v ∧ cell n (reply n) w q v) ↔ BMove n w q b v := by
  by_cases h : OnBoard n v
  · rw [reply_ok small ⟨on.1,on.2.1,h⟩ ne];rfl
  simp [BMove,h]

#print axioms threat
#print axioms start_ok
#print axioms b_step
end KQKLab.Matrix
