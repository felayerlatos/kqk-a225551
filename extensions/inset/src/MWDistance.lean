import MWEscape
import KOrient

/-! Sharp travel-time obstruction. Clock k counts WHITE moves, not plies. -/
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt black placed nextStart flankX Mate ray)
namespace KQKLab
set_option maxHeartbeats 550000

-- This exchange proof began as a local Strata draft; the final bound uses xb.
theorem switchSeat {n : ℕ} {r old : ℤ} {q b u : Pt}
    (ob : OnBoard n b) (nb : ¬DefenseLine q b) (xb : old ≤ b.1)
    (ad : KAdj b u) (ok : Band n old u) (free : ¬DefenseLine q u)
    (nr : r ≤ old) : Ready n r q u := by
  right
  refine ⟨?_, free, b, KCentral.adjFlip ad, ⟨ob, ?_⟩, nb⟩
  · exact le_trans nr ok.2
  · exact le_trans nr xb

def floorX (w : Pt) (k : ℕ) : ℤ := w.1 + k + 1

theorem lastEast {n : ℕ} {w q b W Q : Pt} (hn : 4 ≤ n)
    (st : Start n w q b) (m : WMove n w q b W Q)
    (space : floorX w 1 + 1 < n) (ready : Ready n (floorX w 1) q b) :
    ¬Mate n W Q b := by
  intro mate
  have ob := st.2.2.1
  have ow := st.1.1
  have low : floorX w 1 ≤ b.1 := ready.elim (fun h => by omega) And.left
  unfold floorX at low space
  rcases m with km|qm
  · have eq := km.1
    subst Q
    rcases ready with wide|pair
    · unfold floorX at wide
      have d := km.2.2.1
      simp only [KAdj,abs_le] at d
      have bound := flankX (by omega) ob mate (.inl (by omega))
      exact st.2.2.2.2.2.2.2
        (centre_attack_leftBelow (ray mate.1) (Ne.symm st.2.2.2.2.1) (.inl (by omega)))
    · exact pair.2.1 (ray mate.1)
  · have eq := qm.1
    subst W
    have bound := flankX (by omega) ob mate (.inl (by omega))
    omega

theorem stepEast {n k : ℕ} {w q b W Q : Pt} (hn : 4 ≤ n) (hk : 1 ≤ k)
    (st : Start n w q b) (m : WMove n w q b W Q)
    (live : Attacked W Q b ∨ ∃ u, BMove n W Q b u)
    (space : floorX w (k+1) + 1 < n) (ready : Ready n (floorX w (k+1)) q b) :
    floorX W k + 1 < n ∧ Reply n (floorX W k) W Q b := by
  have ob := st.2.2.1
  obtain ⟨ow,oq,_,ne,_⟩ := placed st m
  have far : W.1+2 ≤ floorX W k := by unfold floorX;omega
  rcases m with km|qm
  · have eq := km.1
    subst Q
    have a := km.2.2.1
    simp only [KAdj,abs_le] at a
    have paid : floorX W k ≤ floorX w (k+1) := by unfold floorX;omega
    refine ⟨by omega,?_⟩
    rcases ready with slack|⟨xb,nb,u,ad,ok,free⟩
    · apply canReply hn ob ow oq ne far (by omega) live
      intro _ _ same
      have vertical : DefenseLine q b := .inl same
      unfold floorX at slack
      exact st.2.2.2.2.2.2.2 (centre_attack_leftBelow vertical (Ne.symm ne) (.inl (by omega)))
    · refine ⟨u,black ok.1 ad (.inl ?_) (.inr free),.inr (switchSeat ob nb xb ad ok free paid)⟩
      exact le_trans far (le_trans paid ok.2)
  · have eq := qm.1
    subst W
    have paid : floorX w k + 1 = floorX w (k+1) := by unfold floorX;omega
    have low : floorX w (k+1) ≤ b.1 := ready.elim (fun h => by omega) And.left
    exact ⟨by omega,canReply hn ob ow oq ne far (by omega) live (by intro a b';omega)⟩

theorem readyClock {n k : ℕ} {w q b : Pt} (hn : 4 ≤ n)
    (st : Start n w q b) (space : floorX w k + 1 < n)
    (ready : Ready n (floorX w k) q b) : ¬ Win n k w q b := by
  induction k generalizing w q b with
  | zero => exact id
  | succ k ih =>
    rintro ⟨W,Q,m,live,all⟩
    by_cases z : k=0
    · subst k
      apply lastEast hn st m space ready
      have no : ¬∃ u, BMove n W Q b u := fun ⟨u,a⟩ => (all u a).2
      exact ⟨live.resolve_right no,no⟩
    obtain ⟨space',u,a,h⟩ := stepEast hn (by omega) st m live space ready
    obtain ⟨nc,win⟩ := all u a
    exact ih (nextStart st m a nc) space' (h.resolve_left nc) win

/-- No edge condition, no hypothesis about the queen's location beyond Start. -/
theorem eastNoWin {n k : ℕ} {w q b : Pt} (hn : 4 ≤ n)
    (st : Start n w q b) (gap : w.1 + k + 2 ≤ b.1) : ¬Win n k w q b := by
  have ob := st.2.2.1.2.1
  exact readyClock hn st (by unfold floorX;omega) (.inl (by unfold floorX;omega))

theorem swapAttack {w q b : Pt} (h : Attacked w q b) : Attacked w.swap q.swap b.swap := by
  obtain ⟨v,hv,k,hk,he,free⟩ := h
  have dir : v.swap ∈ dirs := by
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hv ⊢
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine ⟨v.swap,dir,k,hk,congrArg Prod.swap he,?_⟩
  intro j lo hi eq
  apply free j lo hi
  exact congrArg Prod.swap eq

theorem swapStart {n : ℕ} {w q b : Pt} (st : Start n w q b) : Start n w.swap q.swap b.swap := by
  obtain ⟨a,d,c,e,f,g,i,t⟩:=st
  exact ⟨KCentral.swBd a,KCentral.swBd d,KCentral.swBd c,fun z=>e (congrArg Prod.swap z),
    fun z=>f (congrArg Prod.swap z),fun z=>g (congrArg Prod.swap z),
    fun z=>i (KCentral.swAdj z),fun z=>t (swapAttack z)⟩

open DeepArrival.FileMirror in
theorem rotStart {n : ℕ} {w q b : Pt} (st : Start n w q b) :
    Start n (rot n w) (rot n q) (rot n b) := by
  simp only [Start,ne_eq,board,adj,rotEq] at st ⊢
  exact ⟨st.1,st.2.1,st.2.2.1,st.2.2.2.1,st.2.2.2.2.1,st.2.2.2.2.2.1,st.2.2.2.2.2.2.1,
    fun h => st.2.2.2.2.2.2.2 (by simpa using attack (n:=n) h)⟩

theorem fileBound {n k : ℕ} {w q b : Pt} (hn : 4 ≤ n)
    (st : Start n w q b) (win : Win n k w q b) : |w.1-b.1| ≤ (k:ℤ)+1 := by
  rw [abs_le]
  constructor
  · by_contra h
    exact eastNoWin hn st (by omega) win
  · by_contra h
    exact eastNoWin hn (rotStart st) (by simp only [DeepArrival.FileMirror.rot];omega)
      (DeepArrival.FileMirror.rotateWin win)

/-- For every legal won position on every board n ≥ 4. -/
theorem distanceClock {n k : ℕ} {w q b : Pt} (hn : 4 ≤ n)
    (st : Start n w q b) (win : Win n k w q b) :
    max |w.1-b.1| |w.2-b.2| ≤ (k:ℤ)+1 :=
  max_le (fileBound hn st win) (fileBound hn (swapStart st) (KnightRun.swapWin win))

#print axioms eastNoWin
#print axioms distanceClock
end KQKLab
