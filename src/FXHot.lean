import FXAdvance
import FXFence
import FXRoom
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest

open KCentral (depth nextStart placed)
open KQKLab.Play
set_option maxHeartbeats 1000000

theorem hold {m : Pack} (ok : Grid m) (f : Fence m)
    {n s k : ℕ} {w q b : Pt} {h : ℤ} (big : 8 ≤ s ∧ 2*s ≤ n ∧ n ≤ 2*s+1)
    (st : Start n w q b) (high : 4 ≤ h)
    (clock : h+k+2*(s:ℤ)+2=2*(n:ℤ))
    (here : At (Ridge.Active (m (stage k))) s h w q b) : ¬Win n k w q b := by
  induction k generalizing w q b h with
  | zero => exact id
  | succ k ih =>
    intro win
    have free : ¬DefenseLine (sub q b) O := by have a := here.1; simp [DefenseLine] at a ⊢;omega
    have guard := fencing f high here.2 free
    by_cases last : k=0
    · subst k;exact endgame big st clock guard win
    have pos : 1 ≤ k := by omega
    have inner := room big (by omega) st clock guard win
    obtain ⟨W,Q,mv,_,all⟩ := win
    obtain ⟨_,_,ne,nb,wide⟩ := placed st mv
    have next : Escape (Ridge.Active (m (stage k))) (h+1) (sum s W b) (sub W b) (sub Q b) := by
      have eq : sum s W b = plus (sum s w b) (sub (sub W b) (sub w b)) := by
        simp [Prod.ext_iff,sum,plus];omega
      rw [eq]
      apply relay ok pos high here.2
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
    exact ih (nextStart st mv legal nc) (by omega) (by omega) (res.resolve_left nc) good

#print axioms hold
end KQKLab.Crest
