import EXWallOne

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far black placed nextStart Mate ray pinned flankX)
namespace KQKLab.Wall
set_option maxHeartbeats 800000

local macro "geo" : tactic =>
  `(tactic| (simp [KAdj,abs_le,Prod.ext_iff,OnBoard,Far,DefenseLine] <;> omega))

-- The flank argument also handles larger vertical offsets. Keep the named
-- hypothesis y for callers specializing to the central three ranks.
set_option linter.unusedVariables false in
theorem eastTwo {n : ℕ} {w q b : Pt} (hn : 8 ≤ n) (st : Start n w q b)
    (edge : b.1+1=n) (wx : w.1+3=b.1) (qx : q.1+3=b.1)
    (y : b.2-1 ≤ w.2 ∧ w.2 ≤ b.2+1) (trans : q.2=b.2+2 ∨ q.2=b.2-2)
    (inner : 1 ≤ b.2 ∧ b.2+1<n) : ¬Win n 2 w q b := by
  rintro ⟨W,Q,m,live,all⟩
  have follow (v : Pt) (leg : BMove n W Q b v) : Start n W Q v ∧ Win n 1 W Q v :=
    ⟨nextStart st m leg (all v leg).1,(all v leg).2⟩
  by_cases slow : W.1+3 ≤ b.1
  · have nonmate : ¬Mate n W Q b := by
      intro mate
      have h := flankX (by omega) st.2.2.1 mate (.inl (by omega))
      omega
    have existsReply : ∃ v, BMove n W Q b v := by
      by_contra no
      exact nonmate ⟨live.resolve_right no,no⟩
    obtain ⟨v,leg⟩ := existsReply
    have adj := leg.2.1
    simp only [KAdj,abs_le] at adj
    obtain ⟨sv,win⟩ := follow v leg
    have rim := rimLast hn sv (by omega) win
    omega
  rcases m with km|qm
  · have eq := km.1
    subst Q
    have adj := km.2.2.1
    simp only [KAdj,abs_le] at adj
    rcases trans with up|down
    · by_cases low : W.2 ≤ b.2
      · have leg : BMove n W q b (b.1,b.2+1) :=
          black (by geo) (by geo) (by geo) (.inr (by geo))
        obtain ⟨sv,win⟩ := follow _ leg
        exact eastLast hn sv edge (by geo) qx (.inl (by geo)) win
      · have leg : BMove n W q b (b.1-1,b.2-1) :=
          black (by geo) (by geo) (by geo) (.inr (by geo))
        obtain ⟨sv,win⟩ := follow _ leg
        exact sideLast hn sv (by geo) (by geo) (by geo) (.inl (by geo)) win
    · by_cases high : b.2 ≤ W.2
      · have leg : BMove n W q b (b.1,b.2-1) :=
          black (by geo) (by geo) (by geo) (.inr (by geo))
        obtain ⟨sv,win⟩ := follow _ leg
        exact eastLast hn sv edge (by geo) qx (.inr (by geo)) win
      · have leg : BMove n W q b (b.1-1,b.2+1) :=
          black (by geo) (by geo) (by geo) (.inr (by geo))
        obtain ⟨sv,win⟩ := follow _ leg
        exact sideLast hn sv (by geo) (by geo) (by geo) (.inr (by geo)) win
  · rw [qm.1] at slow;omega

#print axioms eastLast
#print axioms eastTwo
end KQKLab.Wall
