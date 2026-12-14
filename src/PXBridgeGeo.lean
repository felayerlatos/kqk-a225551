import PXSeat
import MWReduction
import MWLaunchWin

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt sm Far depth placed nextStart black)
open KQKLab.Cold (Safe Pair InCold)
open KQKLab.Local KQKLab.Tile KQKLab.Play
namespace KQKLab.Launch
set_option maxHeartbeats 700000

theorem readyExclusion {G : Policy} (proof : Ready G)
    {n s k : ℕ} {w q b : Pt} {h : ℤ} (big : 9 ≤ n ∧ 2*s ≤ n ∧ n ≤ 2*s+1) (st : Start n w q b)
    (clock : h+k+2*(s:ℤ)+4=2*(n:ℤ)) (here : At G s h w q b) :
    ¬Win n k w q b := by
  induction k generalizing w q b h with
  | zero => exact id
  | succ k ih =>
    intro win
    have bd := st.2.2.1
    have limit := proof.1 _ _ _ _ here.2
    have sep := distanceClock (by omega) st win
    have inner : depth n 1 b := by
      simp only [max_le_iff,abs_le] at sep
      simp [depth,Box,sum,OnBoard] at limit bd ⊢
      omega
    obtain ⟨W,Q,mv,_,all⟩ := win
    obtain ⟨_,_,ne,nb,wide⟩ := placed st mv
    have next : Escape G (h+1) (sum s W b) (sub W b) (sub Q b) := by
      have eq : sum s W b = plus (sum s w b) (sub (sub W b) (sub w b)) := by
        simp [Prod.ext_iff,sum,plus];omega
      rw [eq]
      apply proof.2.2 h _ _ _ _ _ here.2
      refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
      · have p := KCentral.farStart st; simp [Far] at p ⊢;omega
      · have p := here.1; simp [DefenseLine] at p ⊢;omega
      · have p := st.2.2.2.1; simp [Prod.ext_iff,sub] at p ⊢;omega
      · simp [Far] at wide ⊢;omega
      · simp [Prod.ext_iff,O,sub] at nb ⊢;omega
      · simp [Prod.ext_iff,sub] at ne ⊢;omega
      · rcases mv with km|qm
        · refine .inl ⟨?_,by rw [km.1]⟩
          have p := km.2.2.1; simp [KAdj,abs_le,sub,Prod.ext_iff] at p ⊢;omega
        · refine .inr ⟨by rw [qm.1],?_⟩
          have p := queenLine qm.2.2.2.2; simp [DefenseLine] at p ⊢;omega
    obtain ⟨u,legal,res⟩ := transport inner next
    obtain ⟨nc,good⟩ := all u legal
    exact ih (nextStart st mv legal nc) (by omega) (res.resolve_left nc) good


abbrev rel (s : ℕ) (x : Pt) : Pt := (x.1-s,x.2-s)
abbrev absPt (s : ℕ) (x : Pt) : Pt := (x.1+s,x.2+s)
abbrev phase (s m : ℕ) : ℤ := ((m:ℤ)+1-s)%2
abbrev home (s : ℕ) : Pt := (0,2*(s:ℤ)-1)

theorem toggle (s m : ℕ) : phase s (m+1) = 1-phase s m := by
  unfold phase; omega

/-- Only the first two plies may use a berth not listed in the crossing ticket. -/
def Dock (m : ℕ) (c : ℤ) (V : Pt) : Prop :=
  (c=0 ∧ V=(1,1)) ∨ (c=1 ∧ V=(0,1)) ∨ (m=0 ∧ V=(1,1)) ∨
  (m=1 ∧ c=0 ∧ V=(0,2))

def Wait (s m z : ℕ) (q b : Pt) : Prop :=
  (z=0 ∧ q=home s ∧ Dock m (phase s m) (rel s b)) ∨
  (1≤z ∧ seat z (phase s m) (rel s b) (rel s q) = true ∧
    ∃ v, KAdj b v ∧ seat z (1-phase s m) (rel s v) (rel s q) = true)

theorem berthBounds {z : ℕ} {c : ℤ} {V : Pt} (hz : z ≤ 3)
    (h : berth z c V = true) : Box 3 V ∧ 1 ≤ sm V := by
  unfold berth at h
  split at h
  · simp [Prod.ext_iff] at h
    simp [Box,sm]; omega
  · split at h
    · simp at h; unfold Box; omega
    · simp [Prod.ext_iff,sm] at h
      rcases h with hr|ex
      · have := of_decide_eq_true hr
        simp [Box,sm]; omega
      · simp [Box,sm]; omega

theorem inRoom {n s z : ℕ} {c : ℤ} {b : Pt}
    (big : 8 ≤ s ∧ 2*s ≤ n ∧ n ≤ 2*s+1) (hz : z ≤ 3)
    (h : berth z c (rel s b) = true) : depth n 1 b ∧ OnBoard n b ∧ 2*(s:ℤ)+1 ≤ sm b := by
  have bounds := berthBounds hz h
  simp [Box,sm] at bounds
  simp [depth,OnBoard,sm]; omega

theorem seatFacts {s z : ℕ} {c : ℤ} {b q : Pt}
    (h : seat z c (rel s b) (rel s q) = true) :
    berth z c (rel s b) = true ∧ ¬DefenseLine q b := by
  simp only [seat,Bool.and_eq_true,Bool.not_eq_true'] at h
  refine ⟨h.1.1,?_⟩
  have off : ¬DefenseLine (rel s q) (rel s b) := by
    intro hit
    have f := ray_ok.mpr hit
    rw [h.1.2] at f
    contradiction
  simp [DefenseLine] at off ⊢; omega

theorem waitFacts {s m z : ℕ} {b q : Pt} (hs : 8 ≤ s)
    (h : Wait s m z q b) : berth z (phase s m) (rel s b) = true ∧ ¬DefenseLine q b := by
  rcases h with ⟨rfl,rfl,d⟩|⟨_,a,_⟩
  · simp [Dock,phase,Prod.ext_iff] at d
    simp [berth,phase,Prod.ext_iff,rel,DefenseLine]; omega
  · exact seatFacts a

theorem safeRegular {n s z : ℕ} {q b : Pt} (hz : 2 ≤ z) (on : OnBoard n b)
    (h : regular z (rel s b) (sub (rel s q) (rel s b)) = true) :
    Safe n s (z-1) q b := by
  simp [regular,sm] at h
  refine ⟨on,?_,?_,?_,?_,?_,?_,?_⟩ <;> (try simp [sm]) <;> omega

end KQKLab.Launch
