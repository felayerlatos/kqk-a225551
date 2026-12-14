import KBase

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far black rankTwo fileTwo)
namespace KQKLab.Push
set_option maxHeartbeats 650000

local macro "geo" : tactic =>
  `(tactic| (simp [KAdj,abs_le,Prod.ext_iff,OnBoard,Far,DefenseLine] <;> omega))

private theorem step {n : ℕ} {x : ℤ} (hn : 5 ≤ n) (l : 0 ≤ x) (r : x < n) :
    ∃ t : ℤ, (t=x+1 ∨ t=x-1) ∧ 0≤t ∧ t<n := by
  by_cases h : x+1<n
  · exact ⟨x+1,by omega⟩
  · exact ⟨x-1,by omega⟩

/- If a remote queen covers both transverse cells, its line runs right
through the king. Otherwise the third cell of an L forces a short queen. -/
set_option linter.unusedVariables false in
theorem remote_live {n : ℕ} {w q b : Pt} (hn : 5 ≤ n) (ow : OnBoard n w)
    (oq : OnBoard n q) (ob : OnBoard n b) (wide : KCentral.Far w b)
    (long : 6 ≤ |q.1-b.1| ∨ 6 ≤ |q.2-b.2|)
    (openSide : (0 < b.1 ∧ b.1+1 < n) ∨ (0 < b.2 ∧ b.2+1 < n)) :
    Attacked w q b ∨ ∃ v, BMove n w q b v := by
  by_cases live : ∃ v, BMove n w q b v
  · exact .inr live
  left
  have pin (v : Pt) (o : OnBoard n v) (adj : KAdj b v) (sep : Far w v) :
      DefenseLine q v := by
    by_contra clear
    exact live ⟨v,black o adj sep (.inr clear)⟩
  have remote : q.1+6 ≤ b.1 ∨ b.1+6 ≤ q.1 ∨ q.2+6 ≤ b.2 ∨ b.2+6 ≤ q.2 := by
    by_contra h
    have a : |q.1-b.1|≤5 := abs_le.mpr (by omega)
    have c : |q.2-b.2|≤5 := abs_le.mpr (by omega)
    omega
  have ne : b≠q := by geo
  unfold OnBoard at ob
  unfold Far at wide
  by_cases dx : w.1+2 ≤ b.1 ∨ b.1+2 ≤ w.1
  · by_cases vert : 0 < b.2 ∧ b.2+1<n
    · have l := pin (b.1,b.2-1) (by geo) (by geo) (by geo)
      have r := pin (b.1,b.2+1) (by geo) (by geo) (by geo)
      have eq : q.1=b.1 := by simp [DefenseLine] at l r;omega
      rcases dx with a|a
      · exact centre_attack_leftBelow (.inl eq) ne (.inl (by omega))
      · exact defense_attack_box (.inl eq) ne (.inl (by omega))
    obtain ⟨y,sy,hy⟩ := step hn ob.2.2.1 ob.2.2.2
    obtain ⟨x,sx,fx⟩ : ∃ x, (x=b.1+1 ∨ x=b.1-1) ∧ (w.1+2≤x ∨ x+2≤w.1) := by
      rcases dx with a|a
      · exact ⟨b.1+1,by omega⟩
      · exact ⟨b.1-1,by omega⟩
    have a := pin (b.1,y) (by geo) (by geo) (by geo)
    have c := pin (x,b.2) (by geo) (by geo) (by geo)
    have d := pin (x,y) (by geo) (by geo) (by geo)
    have row := rankTwo sx a d
    have col := fileTwo sy c d
    omega
  · have dy : w.2+2 ≤ b.2 ∨ b.2+2 ≤ w.2 := by omega
    by_cases horiz : 0 < b.1 ∧ b.1+1<n
    · have l := pin (b.1-1,b.2) (by geo) (by geo) (by geo)
      have r := pin (b.1+1,b.2) (by geo) (by geo) (by geo)
      have eq : q.2=b.2 := by simp [DefenseLine] at l r;omega
      rcases dy with a|a
      · exact centre_attack_leftBelow (.inr (.inl eq)) ne (.inr (by omega))
      · exact defense_attack_box (.inr (.inl eq)) ne (.inr (by omega))
    obtain ⟨x,sx,hx⟩ := step hn ob.1 ob.2.1
    obtain ⟨y,sy,fy⟩ : ∃ y, (y=b.2+1 ∨ y=b.2-1) ∧ (w.2+2≤y ∨ y+2≤w.2) := by
      rcases dy with a|a
      · exact ⟨b.2+1,by omega⟩
      · exact ⟨b.2-1,by omega⟩
    have a := pin (b.1,y) (by geo) (by geo) (by geo)
    have c := pin (x,b.2) (by geo) (by geo) (by geo)
    have d := pin (x,y) (by geo) (by geo) (by geo)
    have row := rankTwo sx a d
    have col := fileTwo sy c d
    omega

example : Attacked (4,2) (0,8) (0,1) ∨ ∃ v, BMove 9 (4,2) (0,8) (0,1) v := by
  apply remote_live (by decide) <;> first | decide | geo

#print axioms remote_live
end KQKLab.Push
