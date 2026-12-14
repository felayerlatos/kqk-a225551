import LXSkew
import LXApproachData
import LXDeep
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

/-! The real-diagonal exceptions in the center. Clipping is only
used for the *new* square after each verified legal move. -/
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096

theorem short_line {n k : ℕ} {w q b : Pt} (hn : 18≤n)
    (st : Start n w q b) (x : doubled n b=(1,-1)) (wk : sub w b=(-2,-1))
    (pay : (n:ℤ)-1≤k) : Win n k w q b := by
  by_cases tail : crop (sub q b)=(-2,-6)
  · exact line_win hn st (by simp only [Prod.ext_iff,doubled] at x;omega) wk tail pay
  have bw : Box 5 (sub w b) := by rw [wk];simp [Box]
  refine redeem hn st x (by simp [Box]) (by decide) (by omega) bw wk ?_ sideLine
  exact pDiff.mpr ⟨insideQ (five_six bw),fun h=>tail (at_dot (five_six bw) (by simp [Box]) h)⟩

theorem short_skew {n k : ℕ} {w q b : Pt} (hn : 18≤n)
    (st : Start n w q b) (x : doubled n b=(3,3)) (wk : sub w b=(-2,-2))
    (pay : (n:ℤ)-1-1≤k) : Win n k w q b := by
  by_cases tail : 5≤|q.1-b.1| ∧ 5≤|q.2-b.2|
  · exact skew_win hn st (by simp only [Prod.ext_iff,doubled] at x;omega) wk tail pay
  have bw : Box 5 (sub w b) := by rw [wk];simp [Box]
  refine redeem hn st x (by simp [Box]) (by decide) (by omega) bw wk ?_ middle
  have on : Pairs (sub w b) (crop (sub q b)) := ⟨five_six bw,crop_in _⟩
  rw [LocalBit,under5,pOr,areaQ (pad_of on) (by simp [Box]) (by simp [Box]),
    areaQ (pad_of on) (by simp [Box]) (by simp [Box]),and_iff_right on,and_iff_right on]
  simp only [Inner,crop,sat,abs_eq_max_neg] at tail ⊢;omega

theorem deep_center {n k : ℕ} {w q b : Pt} (hn : 18≤n)
    (st : Start n w q b) (x : doubled n b=(3,1)) (wk : sub w b=(-2,-1))
    (pay : (n:ℤ)-1-1≤k) : Win n k w q b := by
  have bw : Box 5 (sub w b) := by rw [wk];simp [Box]
  exact redeem hn st x (by simp [Box]) (by decide) (by omega) bw wk (insideQ (five_six bw)) deep

/-- Center without a reserved queen, already on the ring of contact. -/
theorem center2 {n k : ℕ} {L e : ℤ} {w q b : Pt} (hn : 18≤n)
    (ln : (n:ℤ)-1=2*L+e) (be : 0≤e ∧ e≤1) (st : Start n w q b)
    (zero : sub w (L,L)=O) (box : Box 2 (sub w b)) (pay : (n:ℤ)-1-1≤k) :
    Win n k w q b := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp basics e (mem_flags be)) _
    (mem_ring st box)
  rw [plainSquare,Bool.or_eq_true] at t
  have x := located (b:=b) ln zero
  rcases t with except|ok
  · simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,forkGap] at except
    obtain ⟨eq,(t|t)|t⟩ := except
    · rw [eq,t] at x;exact deep_center hn st (by simpa [locate] using x) t pay
    · rw [eq,t] at x
      apply trans_back
      exact deep_center hn (trans_start st) (by simpa [locate,doubled] using congrArg Prod.swap x)
        (congrArg Prod.swap t) pay
    rw [eq,t] at x
    exact short_skew hn st (by simpa [locate] using x) t pay
  exact redeem hn st x (by simp only [locate,Box] at box ⊢;omega) (by decide) (by omega)
    (by unfold Box at *;omega) rfl (insideQ (by unfold Box at *;omega)) ok

private theorem left_mem {i : ℤ} (a : -3≤i ∧ i≤0) : i∈left3 := by
  simp only [left3,List.mem_cons,List.not_mem_nil,or_false];omega

theorem approach2 {n k : ℕ} {L e d : ℤ} {w q b : Pt} (hn : 18≤n)
    (ln : (n:ℤ)-1=2*L+e) (be : 0≤e ∧ e≤1) (st : Start n w q b)
    (pos : 1≤d) (left : L-d≤w.1 ∧ w.1≤L ∧ L-d≤w.2 ∧ w.2≤L)
    (eq : w.1=L-d ∨ w.2=L-d) (box : Box 2 (sub w b))
    (pay : (n:ℤ)-1+(d-1)≤k) : Win n k w q b := by
  by_cases outside : 4≤d
  · simp only [Box] at box
    rcases eq with a|a
    · exact broad hn st box .l (by omega) (by simp [dist];omega)
    exact broad hn st box .d (by omega) (by simp [dist];omega)
  let u := sub w (L,L)
  have bounds : -3≤u.1 ∧ u.1≤0 ∧ -3≤u.2 ∧ u.2≤0 := by dsimp [u];omega
  have prep : preparation e=true := by
    rcases (show e=0 ∨ e=1 from by omega) with h|h
    · exact h.symm ▸ pre0
    exact h.symm ▸ pre1
  have row := List.all_eq_true.mp prep u.1 (left_mem ⟨bounds.1,bounds.2.1⟩)
  have cell := List.all_eq_true.mp row u.2 (left_mem bounds.2.2)
  have t : prepSquare e u (sub w b)=true := List.all_eq_true.mp cell _ (mem_ring st box)
  have x : doubled n b=locate e u (sub w b) := located ln rfl
  simp only [prepSquare,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,compact_eq,forkGap] at t
  rcases t with (noop|⟨⟨he,hu⟩,hw|hw⟩)|ok
  · simp only [u,Prod.ext_iff] at noop;omega
  · rw [he,hu,hw] at x
    exact short_line hn st (by simpa [locate] using x) hw (by omega)
  · rw [he,hu,hw] at x
    apply trans_back
    exact short_line hn (trans_start st) (by simpa [locate,doubled] using congrArg Prod.swap x)
      (congrArg Prod.swap hw) (by omega)
  have cost : negGap u=d := by simp only [negGap,u];omega
  rw [cost] at ok
  exact redeem hn st x (by simp only [locate,Box] at box ⊢;omega)
    (by unfold shallow;split <;> omega) pay (by unfold Box at *;omega) rfl
    (insideQ (by unfold Box at *;omega)) ok

#print axioms center2
#print axioms approach2
end KQKLab.Push
