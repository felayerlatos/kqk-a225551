import JXRail
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

/-! Receding horizon over the doubled, centered square of the black king.
A layer has budget (n-1)+c. The disjunction is recomputed after each
reply; for near-edge instances use the physical wall certificate instead. -/
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

def doubled (n : ℕ) (b : Pt) : Pt := (2*b.1-((n:ℤ)-1),2*b.2-((n:ℤ)-1))
def increment (x d : Pt) : Pt := (x.1+2*d.1,x.2+2*d.2)
def faced (x : Pt) (c : ℤ) (f : Face) := offer f (c+project f x)
def baseFour (x : Pt) (c : ℤ) :=
  faced x c .r ||| faced x c .u ||| faced x c .l ||| faced x c .d
def rimN : List ℕ := [18,19,20,21,22,23,24,25,26,27,28]
def backPt (n : ℕ) (x : Pt) : Pt := ((x.1+n-1)/2,(x.2+n-1)/2)
def tight (n : ℕ) (x : Pt) :=
  let b := backPt n x
  decide (doubled n b = x ∧ 0≤b.1 ∧ b.1<n ∧ 0≤b.2 ∧ b.2<n ∧
    (b.1<5 ∨ (n:ℤ)-6<b.1 ∨ b.2<5 ∨ (n:ℤ)-6<b.2))
def trimRim (x : Pt) (c : ℤ) (m : ℕ) : List ℕ → ℕ
  | [] => m
  | n::ns =>
    if tight n x then shelf (wall n (backPt n x)) ((n:ℤ)-1+c) &&& trimRim x c m ns
    else trimRim x c m ns

theorem untrim {x : Pt} {c : ℤ} {m : ℕ} {w q b : Pt} {ns : List ℕ}
    (h : LocalBit (trimRim x c m ns) w q b) : LocalBit m w q b := by
  induction ns with
  | nil => exact h
  | cons n ns ih =>
    rw [trimRim] at h
    split at h
    · exact ih (pAnd.mp h).2
    exact ih h

theorem pay_rim {x : Pt} {c : ℤ} {m n : ℕ} {w q b : Pt}
    (hn : 18≤n) (ob : OnBoard n b) (a : x=doubled n b)
    (h : Box 19 x) (rim : ¬ KCentral.depth n 5 b)
    (bit : LocalBit (trimRim x c m rimN) w q b) :
    LocalBit (shelf (wall n b) ((n:ℤ)-1+c)) w q b := by
  have inv : backPt n x=b := by rw [a];simp only [Prod.ext_iff,backPt,doubled];omega
  have t : tight n x=true := by
    unfold tight; dsimp only;rw [inv,decide_eq_true_eq]; refine ⟨a.symm,?_⟩
    simp only [KCentral.depth,OnBoard,Nat.cast_ofNat] at rim ob;omega
  have mem : n∈rimN := by
    rw [a] at h
    simp only [Box,doubled,KCentral.depth,Nat.cast_ofNat] at h rim
    have : n≤28 := by omega
    simp only [rimN,List.mem_cons,List.not_mem_nil,or_false];omega
  suffices ∀ ns, n∈ns → LocalBit (trimRim x c m ns) w q b →
      LocalBit (shelf (wall n b) ((n:ℤ)-1+c)) w q b from this _ mem bit
  intro ns
  induction ns with
  | nil => simp
  | cons l ls ih =>
    intro mem' z
    rw [trimRim] at z
    rcases List.mem_cons.mp mem' with eq | tail
    · subst l;rw [if_pos t,inv] at z;exact (pAnd.mp z).1
    apply ih tail
    split at z
    · exact (pAnd.mp z).2
    exact z

theorem four_safe (x : Pt) (c : ℤ) {w q b : Pt} (a : Box 6 (sub w b))
    (hit : LocalBit (baseFour x c) w q b) : q≠b := by
  simp only [LocalBit,baseFour,pOr] at hit
  rcases hit with ((h|h)|h)|h
  · exact offer_safe .r _ a h
  · exact offer_safe .u _ a h
  · exact offer_safe .l _ a h
  · exact offer_safe .d _ a h

theorem four_sound {n k : ℕ} {b : Pt} {c : ℤ} (hn : 18≤n)
    (room : KCentral.depth n 5 b) (budget : (n:ℤ)-1+c≤k) :
    Sound n k b (baseFour (doubled n b) c) := by
  have one (f : Face) : Sound n k b (faced (doubled n b) c f) := by
    apply drive hn f room
    cases f <;> simp only [dist,project,doubled] <;> omega
  intro w q box hit
  simp only [LocalBit,baseFour,pOr] at hit
  rcases hit with ((h|h)|h)|h
  · exact one .r w q box h
  · exact one .u w q box h
  · exact one .l w q box h
  · exact one .d w q box h

def expandAt (x : Pt) :=
  decide (-17≤x.1 ∧ x.1≤17 ∧ -17≤x.2 ∧ x.2≤17)
def progress (t : Pt → ℕ) (x : Pt) := inOpen (fun d => t (increment x d))
def stretchAt (t : Pt → ℕ) (x : Pt) :=
  if expandAt x then previous (progress t x) else 0
def tower (start : ℤ) : ℕ → Pt → ℕ
  | 0 => atPoint fun x => trimRim x start (baseFour x start) rimN
  | r+1 => atPoint fun x =>
    let c := start+(r:ℤ)+1
    trimRim x c (baseFour x c ||| stretchAt (tower start r) x) rimN

theorem inc_eq (n : ℕ) (b v : Pt) :
    increment (doubled n b) (sub v b) = doubled n v := by
  simp [doubled,increment];omega
theorem inc_in {x b v : Pt} (a : expandAt x=true) (adj : KAdj b v) :
    Box 19 (increment x (sub v b)) := by
  simp only [expandAt,decide_eq_true_eq,Box,increment,KAdj,abs_le] at a adj ⊢;omega

theorem tower_sound {n k r : ℕ} {start : ℤ} {b : Pt} (hn : 18≤n) (box : Box 19 (doubled n b))
    (minTime : -12≤start) (budget : (n:ℤ)-1+(start+(r:ℤ))≤k) : Sound n k b (tower start r (doubled n b)) := by
  induction r generalizing k b with
  | zero =>
    rw [tower,atPoint_eq]
    intro w q bw hit
    have t := untrim hit
    refine ⟨four_safe _ _ bw t,?_⟩
    intro st
    by_cases room : KCentral.depth n 5 b
    · exact (four_sound hn room (by omega : (n:ℤ)-1+start≤k) w q bw t).2 st
    exact shelf_win hn (by omega) st bw (pay_rim hn st.2.2.1 rfl box room hit)
  | succ r ih =>
    rw [tower,atPoint_eq]
    intro w q bw hit
    have t := pOr.mp (untrim hit)
    constructor
    · rcases t with h | h
      · exact four_safe _ _ bw h
      unfold stretchAt at h
      split at h
      · exact not_taken bw h
      exact (bit_empty h).elim
    intro st
    by_cases room : KCentral.depth n 5 b
    · rcases t with h | h
      · exact (four_sound hn room (by omega : (n:ℤ)-1+(start+(r:ℤ)+1)≤k) w q bw h).2 st
      unfold stretchAt at h
      split at h
      next ok =>
        cases k with
        | zero => omega
        | succ k =>
          have localOK : Sound n (k+1) b (previous (progress (tower start r) (doubled n b))) := by
            apply open_sound hn room
            intro v _ adj
            have bound := inc_in ok adj
            rw [inc_eq] at bound ⊢
            exact ih bound (by omega)
          exact (localOK w q bw h).2 st
      exact (bit_empty h).elim
    exact shelf_win hn (by omega) st bw (pay_rim hn st.2.2.1 rfl box room hit)

def horizon (x : Pt) (c : ℤ) (r : ℕ) := tower (c-r) r x
def after (x : Pt) (c : ℤ) (r : ℕ) := progress (tower (c-1-r) r) x

theorem atHorizon {n k r : ℕ} {x b w q : Pt} {c : ℤ} (hn : 18≤n)
    (st : Start n w q b) (X : doubled n b=x) (box : Box 19 x)
    (lo : -12+r≤c) (budget : (n:ℤ)-1+c≤k) (bw : Box 6 (sub w b))
    (bit : LocalBit (horizon x c r) w q b) : Win n k w q b := by
  subst x
  exact (tower_sound (start:=c-r) (r:=r) hn box (by omega) (by omega) w q bw bit).2 st

theorem atAfter {n k r : ℕ} {x b w q u p : Pt} {c : ℤ} (hn : 18≤n)
    (st : Start n w q b) (X : doubled n b=x) (box : Box 17 x)
    (room : KCentral.depth n 5 b) (lo : -11+r≤c) (budget : (n:ℤ)-1+c≤k)
    (mv : WMove n w q b u p) (bw : Box 5 (sub u b))
    (bit : LocalBit (after x c r) u p b) : Win n k w q b := by
  subst x
  cases k with
  | zero => omega
  | succ k =>
    have f : Finish n k b (after (doubled n b) c r) := by
      apply open_finish hn room
      intro v _ adj
      have a : expandAt (doubled n b)=true := by rw [expandAt,decide_eq_true_eq];exact box
      have bound := inc_in a adj
      rw [inc_eq] at bound ⊢
      exact tower_sound hn bound (by omega) (by omega)
    exact f w q u p st mv bw bit

#print axioms atHorizon
#print axioms atAfter
end KQKLab.Push
