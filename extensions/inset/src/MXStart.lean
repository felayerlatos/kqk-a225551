import KXApproach
import KXSeat
import JXMarch
import JXRail
import JXMirror

open OMA.S_oeis_a225551
open KCentral (Pt)
open KQKLab.Local
namespace KQKLab.Push
set_option maxHeartbeats 900000

def Plain (n : ℕ) (L : ℤ) : Prop :=
  ∀ (k : ℕ) (q b : Pt), Start n (L,L) q b → (n:ℤ)-1-1≤k → Win n k (L,L) q b

def Boon (n : ℕ) (L e : ℤ) : Prop :=
  ∀ (k : ℕ) (j : ℤ) (b : Pt), (j=e ∨ j=e+2) →
    Start n (L,L-(if j=0 then 1 else 0)) (L+j,L+j) b → (n:ℤ)-1-2≤k →
    Win n k (L,L-(if j=0 then 1 else 0)) (L+j,L+j) b

set_option linter.unusedVariables false in
def OnWay (n : ℕ) (L e : ℤ) : Prop :=
  ∀ (k : ℕ) (d : ℤ) (w q b : Pt), Start n w q b → 1≤d →
    (L-d≤w.1 ∧ w.1≤L ∧ L-d≤w.2 ∧ w.2≤L) → (w.1=L-d ∨ w.2=L-d) →
    Box 2 (sub w b) → (n:ℤ)-1+(d-1)≤k → Win n k w q b

def OnSeat (n : ℕ) (L e : ℤ) : Prop :=
  ∀ (k : ℕ) (d j : ℤ) (b : Pt), Start n (L-d,L-d) (L+j,L+j) b → 1≤d →
    (j=e ∨ j=e+2) → Box 2 (sub (L-d,L-d) b) → (n:ℤ)-1+(d-2)≤k →
    Win n k (L-d,L-d) (L+j,L+j) b

private theorem toward {n k : ℕ} {L e d : ℤ} {w q b u : Pt}
    (hn : 18≤n) (ln : (n:ℤ)-1=2*L+e) (be : 0≤e ∧ e≤1)
    (st : Start n w q b) (left : L-d≤w.1 ∧ w.1≤L ∧ L-d≤w.2 ∧ w.2≤L)
    (budget : (n:ℤ)-1+(d-2)≤(k:ℤ)+1)
    (gap : 3≤|w.1-b.1| ∨ 3≤|w.2-b.2|)
    (on : OnBoard n u) (adj : KAdj w u) (free : u≠q)
    (next : ∀ v, Start n u q v → Win n k u q v) : Win n (k+1) w q b := by
  have ob := st.2.2.1
  unfold OnBoard at ob
  refine march hn st gap on adj free ?_ ?_ (fun v _ => next v)
  · rw [← le_sub_iff_add_le,← le_sub_iff_add_le,abs_le,abs_le];omega
  · rintro ⟨⟨x,y⟩,lip⟩
    rw [abs_le] at x y
    exact edge3 hn st (by simp [Box];omega) lip (by omega)

private theorem seated {n : ℕ} {L e : ℤ} (hn : 18≤n)
    (ln : (n:ℤ)-1=2*L+e) (be : 0≤e ∧ e≤1)
    (boon : Boon n L e) (seat : OnSeat n L e)
    (k : ℕ) (d j : ℤ) (b : Pt) (st : Start n (L-d,L-d) (L+j,L+j) b)
    (pos : 1≤d) (choice : j=e ∨ j=e+2) (budget : (n:ℤ)-1+(d-2)≤k) :
    Win n k (L-d,L-d) (L+j,L+j) b := by
  induction k generalizing d b with
  | zero => omega
  | succ k ih =>
    by_cases close : Box 2 (sub (L-d,L-d) b)
    · exact seat _ d j b st pos choice close budget
    have gap : 3≤|L-d-b.1| ∨ 3≤|L-d-b.2| := by
      simp [Box] at close
      simp only [abs_eq_max_neg];omega
    by_cases last : d=1
    · subst d
      apply toward (d:=1) (u:=(L,L-(if j=0 then 1 else 0))) hn ln be st
        (by dsimp;omega) (by omega) gap
      · simp [OnBoard];split <;> omega
      · simp [KAdj,abs_le,Prod.ext_iff];split <;> omega
      · simp [Prod.ext_iff];split <;> omega
      · exact fun v sv => boon k j v choice sv (by omega)
    have ow := st.1
    simp only [OnBoard] at ow
    apply toward (d:=d) (u:=(L-(d-1),L-(d-1))) hn ln be st (by dsimp;omega) (by omega) gap
    · simp [OnBoard];omega
    · simp [KAdj,abs_le,Prod.ext_iff];omega
    · simp [Prod.ext_iff];omega
    · exact fun v sv => ih (d-1) v sv (by omega) (by omega)

private theorem blocked {n k : ℕ} {L e d : ℤ} {b : Pt} (hn : 18≤n)
    (ln : (n:ℤ)-1=2*L+e) (be : 0≤e ∧ e≤1)
    (boon : Boon n L e) (seat : OnSeat n L e) (pos : 1≤d)
    (st : Start n (L-d,L-d) (L-d+1,L-d+1) b)
    (gap : 3≤|L-d-b.1| ∨ 3≤|L-d-b.2|) (budget : (n:ℤ)-1+(d-1)≤(k:ℤ)+1) :
    Win n (k+1) (L-d,L-d) (L-d+1,L-d+1) b := by
  by_cases diff : 2≤d+e
  · obtain ⟨j,c,mv,inward,far⟩ := choose_seat hn ln be pos diff st
    exact escort hn st gap mv inward far fun v _ sv =>
      seated hn ln be boon seat k d j v sv pos c (by omega)
  rw [show L-d+1=L+0 by omega] at st ⊢
  exact seated hn ln be boon seat _ d 0 b st pos (.inl (by omega)) (by omega)

private theorem lower_half {n : ℕ} {L e x : ℤ} (ln : (n:ℤ)-1=2*L+e)
    (be : 0≤e ∧ e≤1) : ∃ f, flip n f x ≤ L ∧ (flip n f x=x ∨ flip n f x=(n:ℤ)-1-x) := by
  by_cases h : x≤L
  · exact ⟨false,h,.inl rfl⟩
  · exact ⟨true,by simp [flip];omega,.inr rfl⟩

private theorem homeward {n : ℕ} {L e : ℤ} (hn : 18≤n)
    (ln : (n:ℤ)-1=2*L+e) (be : 0≤e ∧ e≤1)
    (plain : Plain n L) (boon : Boon n L e) (way : OnWay n L e) (seat : OnSeat n L e)
    (k : ℕ) (D : ℤ) (w q b : Pt) (st : Start n w q b)
    (bounds : L-D≤w.1 ∧ w.1≤L+e+D ∧ L-D≤w.2 ∧ w.2≤L+e+D)
    (budget : (n:ℤ)-1+(D-1)≤k) : Win n k w q b := by
  induction k generalizing D w q b with
  | zero => omega
  | succ k ih =>
    obtain ⟨ex,x,fx⟩ := lower_half (x:=w.1) ln be
    obtain ⟨ey,y,fy⟩ := lower_half (x:=w.2) ln be
    have left : L-D≤(fold n ex ey w).1 ∧ (fold n ex ey w).1≤L ∧
        L-D≤(fold n ex ey w).2 ∧ (fold n ex ey w).2≤L := by
      simp only [fold];omega
    apply fold_back ex ey
    have hs := fold_start ex ey st
    generalize fold n ex ey w = W, fold n ex ey q = Q, fold n ex ey b = B at left hs ⊢
    clear st bounds x y fx fy w q b
    let d := max (L-W.1) (L-W.2)
    have lim : 0≤d ∧ d≤D := by unfold d;omega
    have range : L-d≤W.1 ∧ W.1≤L ∧ L-d≤W.2 ∧ W.2≤L := by unfold d;omega
    have eq : W.1=L-d ∨ W.2=L-d := by unfold d;omega
    have pay : (n:ℤ)-1+(d-1)≤(↑(k+1:ℕ):ℤ) := by omega
    clear_value d
    by_cases pos : 1≤d
    · by_cases close : Box 2 (sub W B)
      · exact way _ d W Q B hs pos range eq close pay
      have gap : 3≤|W.1-B.1| ∨ 3≤|W.2-B.2| := by
        simp [Box] at close
        simp only [abs_eq_max_neg];omega
      rcases approach_step hn ln be pos hs range eq with
        ⟨u,on,adj,free,bound⟩|⟨rfl,rfl⟩|⟨last,even,rfl,c⟩
      · refine toward (d:=d) hn ln be hs range (by omega) gap on adj free ?_
        exact fun v sv => ih (d-1) u Q v sv (by omega) (by omega)
      · exact blocked hn ln be boon seat pos hs gap (by omega)
      · have center (v : Pt) (s : Start n (L,L-1) (L,L) v) :
            Win n (k+1) (L,L-1) (L,L) v := by
          simpa using boon (k+1) 0 v (.inl even.symm) (by simpa using s) (by omega)
        rcases c with rfl|rfl
        · exact trans_back (center _ (trans_start hs))
        · exact center _ hs
    · have mid : W=(L,L) := by ext <;> dsimp <;> omega
      subst W
      exact plain _ Q B hs (by omega)

theorem assembly {n : ℕ} {L e : ℤ} (hn : 18≤n)
    (ln : (n:ℤ)-1=2*L+e) (be : 0≤e ∧ e≤1)
    (plain : Plain n L) (boon : Boon n L e) (way : OnWay n L e) (seat : OnSeat n L e)
    (w q b : Pt) (st : Start n w q b) : Win n (2*n-3-n/2) w q b := by
  have ow := st.1
  unfold OnBoard at ow
  exact homeward hn ln be plain boon way seat _ L w q b st (by omega) (by omega)

#print axioms assembly
end KQKLab.Push
