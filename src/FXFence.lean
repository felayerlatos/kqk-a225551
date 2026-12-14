import FXMask

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest
set_option maxHeartbeats 800000

private theorem clipped (j : Stage) (w q : Pt) :
    toll j (snap 4 w) q = toll j w q := by
  have a : (snap 4 w).1 ≤ -4 ↔ w.1 ≤ -4 := by simp [snap,trim]
  have b : (snap 4 w).1 = -3 ↔ w.1 = -3 := by simp [snap,trim];omega
  have c : (snap 4 w).1 = -2 ↔ w.1 = -2 := by simp [snap,trim];omega
  have d : (snap 4 w).2 < -3 ↔ w.2 < -3 := by simp [snap,trim]
  have e : 3 < (snap 4 w).2 ↔ 3 < w.2 := by simp [snap,trim]
  have f : -1 ≤ (snap 4 w).2 ↔ -1 ≤ w.2 := by simp [snap,trim]
  have g : (snap 4 w).2 ≤ 1 ↔ w.2 ≤ 1 := by simp [snap,trim]
  have h : -2 ≤ (snap 4 w).2 ↔ -2 ≤ w.2 := by simp [snap,trim]
  have i : (snap 4 w).2 ≤ 2 ↔ w.2 ≤ 2 := by simp [snap,trim]
  have k : (snap 4 w).2 < 0 ↔ w.2 < 0 := by simp [snap,trim]
  have l : 0 < (snap 4 w).2 ↔ 0 < w.2 := by simp [snap,trim]
  cases j <;> simp only [toll,a,b,c,d,e,f,g,h,i,k,l]

private theorem sameToll (j : Stage) (w : Pt) {q Q : Pt}
    (same : q=Q ∨ (¬Box 3 q ∧ ¬Box 3 Q)) : toll j (snap 4 w) Q = toll j w q := by
  rw [clipped]
  rcases same with rfl|⟨a,b⟩
  · rfl
  · cases j <;> simp only [toll,away a,away b,Bool.false_and]

private theorem reflect (w : Pt) : mirror (snap 4 w) = snap 4 (mirror w) := by
  simp [mirror,snap,trim,Prod.ext_iff];omega

private theorem side {j : Stage} {a : ℕ} {X w q d : Pt}
    (t : fenceSide j a w q d = true) (hd : Box 1 d) (bd : Box 4 X) (bit : lit a X) :
    (toll j w q = 0 ∧ Box 4 X) ∨
    (toll j w q = 1 ∧ Box 4 (sub X d)) ∨
    (toll j w q = 2 ∧ Box 4 (sub (sub X d) d)) := by
  have range : toll j w q = 0 ∨ toll j w q = 1 ∨ toll j w q = 2 := by
    cases j <;> unfold toll <;> simp only <;> split_ifs <;> omega
  have b : Box 6 X := by unfold Box at bd ⊢;omega
  have b' : Box 6 (sub X d) := by simp [Box] at bd hd ⊢;omega
  rcases range with h|h|h
  · exact .inl ⟨h,bd⟩
  · simp [fenceSide,h] at t
    exact .inr (.inl ⟨h,in_rect (by unfold Box at b' ⊢;omega) ((hit_push b hd).mp (hit_cover t bit))⟩)
  · simp [fenceSide,h] at t
    have once := (hit_push b hd).mp (hit_cover t bit)
    exact .inr (.inr ⟨h,in_rect (by simp [Box] at b' hd ⊢;omega) ((hit_push b' hd).mp once)⟩)

private theorem cellGuard {m : Pack} (f : Fence m) {j : Stage} {X w q : Pt}
    (cell : Cell (m j) false X w q) (free : ¬DefenseLine q O) : Guard j 4 X w q := by
  have pick : ∃ Q ∈ ((0,4) :: sources), code q = code Q ∧ (q=Q ∨ (¬Box 3 q ∧ ¬Box 3 Q)) := by
    by_cases near : Box 3 q
    · exact ⟨q,List.mem_cons.mpr (.inr (source_mem near free)),rfl,.inl rfl⟩
    · have far : ¬Box 3 (0,4) := by simp [Box]
      exact ⟨(0,4),List.mem_cons.mpr (.inl rfl),by simp [code,away near,away far],.inr ⟨near,far⟩⟩
  obtain ⟨Q,mem,codeEq,same⟩ := pick
  have bound : Box 4 (snap 4 w) := by simp [Box,snap,trim]
  have lab : label (snap 4 w) = label w := by simp [label,snap,trim]
  have bit : lit (piece (m j false) false (snap 4 w) Q) X := by
    unfold piece
    rw [lab,←codeEq]
    exact cell.2
  have test := f j _ bound Q mem
  simp only [edgeTest,Bool.and_eq_true] at test
  obtain ⟨⟨⟨e,wst⟩,north⟩,south⟩ := test
  have bd : Box 4 X := cell.1
  refine ⟨bd,?_,?_,?_,?_⟩
  · have h := side e (by simp [Box]) bd bit
    rw [sameToll j w same] at h
    simp [Box] at h;omega
  · have h := side wst (by simp [Box]) bd bit
    have rev : mirror q=mirror Q ∨ (¬Box 3 (mirror q) ∧ ¬Box 3 (mirror Q)) := by
      simp [mirror,Box,Prod.ext_iff] at same ⊢;omega
    rw [reflect,sameToll j _ rev] at h
    simp [Box] at h;omega
  · have h := side north (by simp [Box]) bd bit
    have rev : q.swap=Q.swap ∨ (¬Box 3 q.swap ∧ ¬Box 3 Q.swap) := by
      simp [Box,Prod.ext_iff] at same ⊢;omega
    have eq : (snap 4 w).swap = snap 4 w.swap := rfl
    rw [eq,sameToll j _ rev] at h
    simp [Box] at h;omega
  · have h := side south (by simp [Box]) bd bit
    have rev : mirror q.swap=mirror Q.swap ∨ (¬Box 3 (mirror q.swap) ∧ ¬Box 3 (mirror Q.swap)) := by
      simp [mirror,Box,Prod.ext_iff] at same ⊢;omega
    have eq : (snap 4 w).swap = snap 4 w.swap := rfl
    rw [eq,reflect,sameToll j _ rev] at h
    simp [Box] at h;omega

theorem fencing {m : Pack} (f : Fence m) {j : Stage} {h : ℤ} {X w q : Pt}
    (hi : 4 ≤ h) (live : Ridge.Active (m j) h X w q) (off : ¬DefenseLine q O) :
    Guard j h X w q := by
  rcases live with ⟨rfl,_⟩|⟨_,shift,small,cell⟩
  · omega
  · have g := cellGuard f cell off
    simp [Guard,Box] at small g ⊢;omega

#print axioms fencing
end KQKLab.Crest
