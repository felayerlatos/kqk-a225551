import KXGreedy
import MWLocal

open OMA.S_oeis_a225551
open KCentral (Pt)
open KQKLab.Local
open private motion from KXGreedy
namespace KQKLab.Push

def Trail (h x y : ℤ) : Prop :=
  -h≤x ∧ x≤h ∧ (x+2≤y → x=h) ∧ (y+2≤x → x= -h)

def Passed (u p v : Pt) : Prop :=
  (0<p.2 ∧ p.2≤u.2 ∧ p.2<v.2) ∨ (p.2<0 ∧ u.2≤p.2 ∧ v.2<p.2)

def Chain (h : ℤ) (u p v : Pt) : Prop :=
  Trail h u.2 v.2 ∧ (Trail h u.1 v.1 ∨
    (Trail (h-1) u.1 v.1 ∧ |p.1|=|p.2| ∧ |p.2|≤h ∧ Passed u p v))

private theorem follow {o w b v h : ℤ} (t : Trail h (w-o) (b-o)) (a : |b-v|≤1) :
    Trail (h+1) (stride w b-o) (v-o) := by
  have m := motion w b
  unfold Trail at t ⊢
  rw [abs_le] at a
  omega

private theorem boundary {o w b q h : ℤ} (t : Trail h (w-o) (b-o))
    (eq : stride w b = q) (d : 2≤|w-b|) :
    |q-o|=h+1 ∧ ((q=o+h+1 ∧ q<b) ∨ (q=o-h-1 ∧ b<q)) := by
  have m := motion w b
  unfold Trail at t
  simp only [abs_eq_max_neg] at d ⊢
  omega

private theorem across_of_passed {o w q b : Pt}
    (h : Passed (sub w o) (sub q o) (sub b o)) : Across w q b := by
  simp only [Passed,Across] at h ⊢
  omega

theorem track_step {n : ℕ} {o w q b : Pt} {h : ℤ} (st : Start n w q b)
    (gap : 3≤|w.1-b.1| ∨ 3≤|w.2-b.2|) (ge : 0≤h)
    (ch : Chain h (sub w o) (sub q o) (sub b o)) :
    ∃ u, OnBoard n u ∧ KAdj w u ∧ u≠q ∧ ∀ v, KAdj b v → Start n u q v →
      Chain (h+1) (sub u o) (sub q o) (sub v o) := by
  obtain ⟨ty,tx⟩ := ch
  obtain ⟨on,adj⟩ := aim_on st
  by_cases hit : chaseStep w b=q
  · have t := tx.resolve_right (fun e => no_hit (across_of_passed e.2.2.2) hit)
    obtain ⟨dx,dy⟩ := hit_queen st gap hit
    have ex := congrArg Prod.fst hit
    have ey := congrArg Prod.snd hit
    change stride w.1 b.1=q.1 at ex
    change stride w.2 b.2=q.2 at ey
    have ax := boundary (o:=o.1) t ex dx
    have ay := boundary (o:=o.2) ty ey dy
    have mx := motion w.1 b.1
    have my := motion w.2 b.2
    refine ⟨(w.1,q.2),?_,?_,?_,?_⟩
    · exact ⟨st.1.1,st.1.2.1,st.2.1.2.2⟩
    · simp [KAdj,Prod.ext_iff,abs_le]
      simp only [abs_eq_max_neg] at dy
      omega
    · simp [Prod.ext_iff]
      simp only [abs_eq_max_neg] at dx
      omega
    intro v a sv
    have ac := begin_across st gap hit a sv
    have fy := follow (o:=o.2) ty a.2.2
    rw [ey] at fy
    refine ⟨fy,.inr ⟨?_,ax.1.trans ay.1.symm,ay.1.le,?_⟩⟩
    · have av := abs_le.mp a.2.1
      simp only [Trail] at t ⊢
      simp only [abs_eq_max_neg] at dx
      omega
    · have av := abs_le.mp a.2.2
      simp only [Across,Passed] at ac ⊢
      omega
  refine ⟨_,on,adj,hit,?_⟩
  intro v a sv
  refine ⟨follow (o:=o.2) ty a.2.2,?_⟩
  rcases tx with t | ⟨t,eq,le,p⟩
  · exact .inl (follow (o:=o.1) t a.2.1)
  refine .inr ⟨?_,eq,by omega,?_⟩
  · rw [show h+1-1=h-1+1 by omega]
    exact follow (o:=o.1) t a.2.1
  · have ac := keep_across (across_of_passed p) a sv
    have av := abs_le.mp a.2.2
    simp only [Across,Passed] at ac p ⊢
    omega

#print axioms track_step
end KQKLab.Push
