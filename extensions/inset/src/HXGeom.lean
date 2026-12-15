import HXSpec

open OMA.S_oeis_a225551
open KCentral (Pt)
namespace KQKLab.Matrix

theorem adj_iff {x y : Pt} : KAdj x y ↔ ∃ d ∈ dirs, y=go x d 1 := by
  constructor
  · intro a
    refine ⟨(y.1-x.1,y.2-x.2),?_,?_⟩
    · simp [KAdj,abs_le,Prod.ext_iff] at a
      simp [dirs];omega
    · simp [go]
  · rintro ⟨d,mem,rfl⟩
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [KAdj,abs_le,Prod.ext_iff,go]

theorem pad_step {n : ℕ} {x d : Pt} (on : OnBoard n x) (dir : d ∈ dirs) :
    pad n (go x d 1) := by
  have step : KAdj x (go x d 1) := adj_iff.mpr ⟨d,dir,rfl⟩
  simp only [KAdj,abs_le] at step
  unfold pad
  unfold OnBoard at on
  omega

private theorem go_succ (q d : Pt) (j : ℕ) :
    go q d (j+1) = go (go q d j) d 1 := by
  simp [go,add_mul,add_assoc]

/-- The next cell is queried only after every preceding gap has been
certified on board. No truth value outside the padding is used. -/
private theorem prefixPad {n k : ℕ} {q d : Pt} {gap blocked : Pt → Prop}
    (on : OnBoard n q) (dir : d ∈ dirs)
    (pass : ∀ p, pad n p → (gap p ↔ OnBoard n p ∧ ¬ blocked p))
    (clear : ∀ j : ℕ, 1 ≤ j → j < k → gap (go q d j)) :
    ∀ j : ℕ, j ≤ k → pad n (go q d j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [pad,go,OnBoard] at on ⊢;omega
  | succ j ih =>
    intro le
    rw [go_succ]
    apply pad_step _ dir
    by_cases zero : j=0
    · simpa [zero,go] using on
    · exact ((pass _ (ih (by omega))).mp (clear j (by omega) le)).1

private theorem segment {n k : ℕ} {q d : Pt} (small : n ≤ 17)
    (on : OnBoard n q) (dir : d ∈ dirs) (last : OnBoard n (go q d k)) :
    k ≤ 2^4 ∧ ∀ j : ℕ, j < k → OnBoard n (go q d j) := by
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at dir
  rcases dir with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    constructor
  all_goals first | (intro j hj; simp [OnBoard,go] at on last ⊢;omega) | (simp [OnBoard,go] at on last;omega)

theorem ray_iff {n : ℕ} {q : Pt} {gap dest blocked : Pt → Prop}
    (small : n ≤ 17) (on : OnBoard n q)
    (pass : ∀ p, pad n p → (gap p ↔ OnBoard n p ∧ ¬ blocked p))
    (target : ∀ p, pad n p → dest p → OnBoard n p) :
    ClearRay q gap dest ↔ ∃ p, OnBoard n p ∧ dest p ∧ Reach blocked q p := by
  constructor
  · rintro ⟨d,dir,k,pos,_,hit,clear⟩
    have within := prefixPad on dir pass clear
    refine ⟨_,target _ (within k le_rfl) hit,hit,d,dir,k,pos,rfl,?_⟩
    intro j lo hi
    exact ((pass _ (within j hi.le)).mp (clear j lo hi)).2
  · rintro ⟨p,last,hit,d,dir,k,pos,rfl,clear⟩
    obtain ⟨bd,between⟩ := segment (k:=k) small on dir last
    refine ⟨d,dir,k,pos,bd,hit,?_⟩
    intro j lo hi
    have inside := between j hi
    apply (pass _ (by unfold OnBoard at inside; unfold pad;omega)).mpr
    exact ⟨inside,clear j lo hi⟩

#print axioms adj_iff
#print axioms pad_step
#print axioms ray_iff
end KQKLab.Matrix
