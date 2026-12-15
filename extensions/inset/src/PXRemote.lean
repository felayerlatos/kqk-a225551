import PXSeat

/-! Quotient for the *new* queen after a cold queen slide. On the possible
seats (all inside the three-square box), a queen outside the nine-square
box casts at most one line, including the auxiliary checks from the wings. -/
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile
namespace KQKLab.Launch

set_option maxHeartbeats 1200000

def Remote (Q R : Pt) : Prop :=
  ¬Box 9 Q ∧ ¬Box 9 R ∧
  (∀ v, Box 3 v → (DefenseLine Q v ↔ DefenseLine R v)) ∧
  (∀ i : ℤ, -3 ≤ i → i ≤ 3 → (Q.1=i ↔ R.1=i) ∧ (Q.2=i ↔ R.2=i))

def cols (n : ℕ) : List ℤ := (List.range (2*n+1)).map fun (i : ℕ) => (i:ℤ) - n
def region (n : ℕ) : List Pt := (cols n).flatMap fun i => (cols n).map fun j => (i,j)
def outside : List Pt := [(10,17)] ++
  (cols 3).map (fun i => (i,10)) ++ (cols 3).map (fun i => (10,i)) ++
  (cols 6).map (fun j => (10,j-10)) ++ (cols 6).map (fun j => (10,10-j))
def targets : List Pt := region 9 ++ outside

@[simp] theorem cols_ok {n : ℕ} {x : ℤ} :
    x ∈ cols n ↔ -(n:ℤ) ≤ x ∧ x ≤ (n:ℤ) := by
  simp only [cols,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,h,rfl⟩;omega
  · rintro ⟨l,r⟩;exact ⟨(x+n).toNat,by omega,by omega⟩

@[simp] theorem region_ok {n : ℕ} {v : Pt} : v ∈ region n ↔ Box n v := by
  obtain ⟨x,y⟩ := v
  simp [region,Box,and_assoc]

local macro "rem" : tactic =>
  `(tactic| (
    refine ⟨?_,?_,?_,?_⟩
    · unfold Box;omega
    · simp [Box]
    · intro v b; simp [Box,DefenseLine] at b ⊢; omega
    · intro i l r; dsimp; omega))

theorem representative (Q : Pt) :
    ∃ R ∈ targets, Q=R ∨ Remote Q R := by
  by_cases h : Box 9 Q
  · exact ⟨Q,List.mem_append.mpr (.inl (region_ok.mpr h)), .inl rfl⟩
  unfold Box at h
  by_cases a : -3 ≤ Q.1 ∧ Q.1 ≤ 3
  · refine ⟨(Q.1,10), ?_, .inr (by rem)⟩
    simp [targets,outside,a]
  by_cases b : -3 ≤ Q.2 ∧ Q.2 ≤ 3
  · refine ⟨(10,Q.2), ?_, .inr (by rem)⟩
    simp [targets,outside,b]
  by_cases c : -6 ≤ Q.1+Q.2 ∧ Q.1+Q.2 ≤ 6
  · refine ⟨(10,Q.1+Q.2-10), ?_, .inr (by rem)⟩
    apply List.mem_append.mpr;right
    apply List.mem_append.mpr;left
    apply List.mem_append.mpr;right
    exact List.mem_map.mpr ⟨_,cols_ok.mpr c,rfl⟩
  by_cases d : -6 ≤ Q.1-Q.2 ∧ Q.1-Q.2 ≤ 6
  · refine ⟨(10,10-(Q.1-Q.2)), ?_, .inr (by rem)⟩
    apply List.mem_append.mpr;right
    apply List.mem_append.mpr;right
    exact List.mem_map.mpr ⟨_,cols_ok.mpr d,rfl⟩
  exact ⟨(10,17),by simp [targets,outside], .inr (by rem)⟩

theorem berth_box {z : ℕ} {c : ℤ} {V : Pt} (hz : z≤3) (h : berth z c V = true) :
    Box 3 V := by
  unfold berth at h
  split at h
  · simp [Prod.ext_iff] at h
    unfold Box;omega
  · split at h
    · have l := of_decide_eq_true h
      unfold Box;omega
    · simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Prod.ext_iff] at h
      rcases h with r|r
      · have x := of_decide_eq_true r
        unfold sm at x
        unfold Box;omega
      · unfold Box;omega

private theorem wing_remote {p V : Pt} (c : ℤ) (f : ¬Box 4 p) :
    wing c V p =
      (V == (1,0) || (V == (2,0) && decide (c ≠ 0)) ||
        (V == (2,1) && c == 0 && !ray p (0,-1))) := by
  have a : p ≠ (-2,-1) := by intro e;subst p;exact f (by simp [Box])
  have b : p ≠ (-1,2) := by intro e;subst p;exact f (by simp [Box])
  have d : p ≠ (-1,-3) := by intro e;subst p;exact f (by simp [Box])
  apply Bool.eq_iff_iff.mpr
  by_cases e : c = 0 <;> simp [wing,e,a,b,d,away f]

private theorem extra_remote {p : Pt} (V : Pt) (f : ¬Box 4 p) : extra V p = false := by
  have a : p ≠ (-3,1) := by intro e;subst p;exact f (by simp [Box])
  have b : p ≠ (-2,-1) := by intro e;subst p;exact f (by simp [Box])
  have d : flip p ≠ (-3,1) := by simp [flip,Prod.ext_iff];unfold Box at f; omega
  have e : flip p ≠ (-2,-1) := by simp [flip,Prod.ext_iff];unfold Box at f; omega
  simp [extra,farWing,a,b,d,e]

private theorem one_remote {Q V : Pt} (c : ℤ) (f : ¬Box 4 (sub Q V)) :
    one c V (sub Q V) =
      (V == (1,1) ||
        (V == (1,0) || (V == (2,0) && decide (c ≠ 0)) ||
        (V == (2,1) && c == 0 && !ray Q (2,0))) ||
        (flip V == (1,0) || (flip V == (2,0) && decide (c ≠ 0)) ||
        (flip V == (2,1) && c == 0 && !ray Q (0,2)))) := by
  have b : sub Q V ≠ (-1,2) := by intro e;rw [e] at f;exact f (by simp [Box])
  have d : sub Q V ≠ (2,-1) := by intro e;rw [e] at f;exact f (by simp [Box])
  have g : ¬Box 4 (flip (sub Q V)) := by simp [Box] at f ⊢; omega
  simp only [one,wing_remote c f,wing_remote c g,bne_iff_ne.mpr b,bne_iff_ne.mpr d,
    Bool.and_true]
  apply Bool.eq_iff_iff.mpr
  by_cases e : V=(2,1)
  · subst V
    have t : ray (sub Q (2,1)) (0,-1) = ray Q (2,0) := by
      apply Bool.eq_iff_iff.mpr; simp [DefenseLine];omega
    rw [t];simp [flip]
  by_cases k : flip V=(2,1)
  · have v : V=(1,2) := by simp [flip,Prod.ext_iff] at k ⊢;tauto
    subst V
    have t : ray (flip (sub Q (1,2))) (0,-1) = ray Q (0,2) := by
      apply Bool.eq_iff_iff.mpr; simp [DefenseLine];omega
    rw [t];simp [flip]
  simp [e,k]

theorem remote_seat {z : ℕ} {c : ℤ} {V Q R : Pt} (hz : z ≤ 3) (h : Remote Q R)
    (pass : seat z c V R = true) : seat z c V Q = true := by
  unfold seat at pass ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,ray_ok] at pass ⊢
  obtain ⟨⟨ber,offR⟩,cond⟩ := pass
  have box := berth_box hz ber
  obtain ⟨fq,fr,lines,eqs⟩ := h
  refine ⟨⟨ber,fun f => offR ((lines V box).mp f)⟩,?_⟩
  have bq : ¬Box 4 (sub Q V) := by simp [Box] at box fq ⊢;omega
  have br : ¬Box 4 (sub R V) := by simp [Box] at box fr ⊢;omega
  split at cond
  · rename_i e;rw [if_pos e,one_remote c bq]
    have eqRay (v : Pt) (b : Box 3 v) : ray Q v = ray R v :=
      Bool.eq_iff_iff.mpr (by rw [ray_ok,ray_ok]; exact lines v b)
    rw [eqRay (2,0) (by simp [Box]),eqRay (0,2) (by simp [Box]),←one_remote c br]
    exact cond
  · rename_i e;rw [if_neg e]
    simp only [extra_remote V br,Bool.and_false,Bool.or_false,regular,decide_eq_true_eq] at cond
    simp only [extra_remote V bq,Bool.and_false,Bool.or_false,regular,decide_eq_true_eq]
    obtain ⟨l,r,x,y,g1,g2⟩ := cond
    refine ⟨l,r,x,y,?_,?_⟩
    · intro a b
      exact g1 a (by have := (eqs (V.1+1) (by omega) (by omega)).1;omega)
    · intro a b
      exact g2 a (by have := (eqs (V.2+1) (by omega) (by omega)).2;omega)

theorem back {z : ℕ} {c : ℤ} {V Q R : Pt} (hz : z≤2) (box : Box 3 V)
    (h : Remote Q R) (g : Next z c V R) : Next z c V Q := by
  rcases g with ⟨ad,_⟩|⟨u,v,one,two,first,second⟩
  · have fr := h.2.1
    simp [Box,KAdj,abs_le] at box ad fr;omega
  · exact .inr ⟨u,v,one,two,remote_seat (by omega) h first,remote_seat (by omega) h second⟩

#print axioms representative
#print axioms remote_seat
end KQKLab.Launch
