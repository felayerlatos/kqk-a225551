import JXDrive
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def close (h : ℤ) := strict &&& ks (-h,-h) (h,h)
def zone (f : Face) :=
  match f with
  | .r => ks (-2,-2) (-2,2)
  | .u => ks (-2,-2) (2,-2)
  | .l => ks (2,-2) (2,2)
  | .d => ks (-2,2) (2,2)
def onAxis (f : Face) := close 2 &&& zone f
def price (e : ℤ) := max (e+7) (2*e+4)
def edgeGuard (z : Pt) : Bool := decide (z.1≤ -4 ∨ 4≤z.1 ∨ z.2≤ -4 ∨ 4≤z.2)
def lipGuard (z : Pt) : Bool := decide (z.1≤ -8 ∨ 8≤z.1 ∨ z.2≤ -8 ∨ 8≤z.2)

def nearChecks (z : Pt) : Bool :=
   (!lipGuard z || limited (close 3) (shelf z 8)) &&
   (!edgeGuard z || limited (close 2) (shelf z 14)) &&
   faces.all fun f => decide (4<capDist z f) || limited (onAxis f) (shelf z (price (capDist z f)))

theorem edges_checked : checkMap nearChecks = true := by decide +kernel
theorem planes_checked : (faces.all fun f =>
    limited (close 2) (offer f 6) && limited (onAxis f) (offer f 4)) = true := by decide +kernel

theorem closed {n : ℕ} {w q b : Pt} {h : ℤ}
    (st : Start n w q b) (a : Box h (sub w b)) (lo : 0≤h) (hi : h≤5) :
    LocalBit (close h) w q b := by
  have bw : Box 5 (sub w b) := by unfold Box at *;omega
  refine pAnd.mpr ⟨strict_enter st bw,?_⟩
  have on : Pairs (sub w b) (crop (sub q b)) := ⟨five_six bw,crop_in _⟩
  rw [areaK (pad_of on) (by simp [Box];omega) (by simp [Box];omega)]
  exact ⟨on,a⟩

theorem onAxis_enter {n : ℕ} {w q b : Pt} {f : Face}
    (st : Start n w q b) (a : Box 2 (sub w b)) (e : project f (sub w b)= -2) :
    LocalBit (onAxis f) w q b := by
  refine pAnd.mpr ⟨closed st a (by decide) (by decide),?_⟩
  have on : Pairs (sub w b) (crop (sub q b)) := ⟨by unfold Box at *;omega,crop_in _⟩
  cases f <;> rw [zone,areaK (pad_of on) (by simp [Box]) (by simp [Box]),and_iff_right on] <;>
    simp only [Box,project,Inner] at a e ⊢ <;> omega

private theorem threshold {n : ℕ} {b : Pt} (hn : 18≤n) (ob : OnBoard n b)
    (m : ¬KCentral.depth n 5 b) : edgeGuard (wall n b)=true := by
  rw [edgeGuard,decide_eq_true_eq]
  simp only [wall,ridge,OnBoard,KCentral.depth,Nat.cast_ofNat] at *;omega

theorem edge3 {n k : ℕ} {w q b : Pt} (hn : 18≤n)
    (st : Start n w q b) (a : Box 3 (sub w b)) (lip : ¬KCentral.depth n 1 b)
    (budget : 8≤k) : Win n k w q b := by
  have o := st.2.2.1
  have t := getMap edges_checked (ridged hn o)
  have m : lipGuard (wall n b)=true := by
    rw [lipGuard,decide_eq_true_eq]
    simp only [wall,ridge,OnBoard,KCentral.depth] at lip o ⊢;omega
  have s := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp t).1).1
  rw [m,Bool.not_true,Bool.false_or] at s
  exact shelf_win hn (by omega : (8:ℤ)≤k) st (by unfold Box at *;omega)
    (included s (closed st a (by decide) (by decide)))

theorem edge2 {n k : ℕ} {w q b : Pt} (hn : 18≤n)
    (st : Start n w q b) (a : Box 2 (sub w b)) (rim : ¬KCentral.depth n 5 b)
    (budget : 14≤k) : Win n k w q b := by
  have t := getMap edges_checked (ridged hn st.2.2.1)
  have s := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp t).1).2
  rw [threshold hn st.2.2.1 rim,Bool.not_true,Bool.false_or] at s
  exact shelf_win hn (by omega : (14:ℤ)≤k) st (by unfold Box at *;omega)
    (included s (closed st a (by decide) (by decide)))

theorem broad {n k : ℕ} {w q b : Pt} (hn : 18≤n)
    (st : Start n w q b) (a : Box 2 (sub w b)) (f : Face)
    (base : 14 ≤ k) (budget : 2*dist n b f+6≤k) : Win n k w q b := by
  by_cases r : KCentral.depth n 5 b
  · have m := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp planes_checked f (face_mem f))).1
    have ok := included m (closed st a (by decide) (by decide))
    exact (drive hn f r budget w q (by unfold Box at *;omega) ok).2 st
  exact edge2 hn st a r base

/-- White two ranks behind the black king on the chosen axis.
No condition on the initial queen beyond a legal start. -/
theorem outward {n k : ℕ} {w q b : Pt} (hn : 18≤n)
    (st : Start n w q b) (a : Box 2 (sub w b)) (f : Face)
    (lead : project f (sub w b)= -2) (budget : price (dist n b f)≤k) :
    Win n k w q b := by
  have bw : Box 6 (sub w b) := by unfold Box at *;omega
  have seed := onAxis_enter st a lead
  unfold price at budget
  by_cases r : KCentral.depth n 5 b
  · have m := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp planes_checked f (face_mem f))).2
    exact (drive hn f r (by omega : 2*dist n b f+4≤k) w q bw (included m seed)).2 st
  by_cases high : 5≤dist n b f
  · exact edge2 hn st a r (by omega)
  have t := getMap edges_checked (ridged hn st.2.2.1)
  have s := List.all_eq_true.mp (Bool.and_eq_true_iff.mp t).2 f (face_mem f)
  have cap := charge_cap hn st.2.2.1 f
  rw [decide_eq_false (by omega : ¬4<capDist (wall n b) f),Bool.false_or] at s
  exact shelf_win hn (by unfold price;omega : price (capDist (wall n b) f)≤k)
    st bw (included s seed)

#print axioms broad
#print axioms outward
#print axioms edge3
end KQKLab.Push
