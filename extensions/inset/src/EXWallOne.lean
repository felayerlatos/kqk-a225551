import MWPlay

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far black placed nextStart Mate ray pinned flankX)
namespace KQKLab.Wall
set_option maxHeartbeats 800000

local macro "geo" : tactic =>
  `(tactic| (simp [KAdj,abs_le,Prod.ext_iff,OnBoard,Far,DefenseLine] <;> omega))

-- Axis-swapped counterpart of core/KBase.lean:151; the trimmed core stops after flankX.
-- Adapted from credit-switch49-win/verified/KBase.lean:180–208.
open KCentral (rankTwo fileTwo) in
private theorem mateY {n : Nat} {w q b : Pt} (hn : 2 ≤ n) (o : OnBoard n b)
    (m : Mate n w q b) (f : w.2+2 ≤ b.2 ∨ b.2+2 ≤ w.2) :
    ((b.2=0 ∨ b.2+1=n) ∧ w.2≤b.2+2 ∧ b.2≤w.2+2) ∧ b.2-1 ≤ q.2 ∧ q.2 ≤ b.2+1 := by
  unfold OnBoard at o
  let y := if b.1+1<n then b.1+1 else b.1-1
  have yb : (y=b.1+1 ∨ y=b.1-1) ∧ 0≤y ∧ y<n := by dsimp [y];split <;>omega
  have z := pinned (z:=(y,b.2)) m (by geo) (by geo) (by unfold Far; dsimp; omega)
  have r := ray m.1
  have atx := rankTwo yb.1 r z.2
  refine ⟨?_,atx⟩
  by_contra hh
  let x := if (w.2<b.2 ∧ b.2+1<n) ∨ b.2=0 then b.2+1 else b.2-1
  have xb : (x=b.2+1 ∨ x=b.2-1) ∧ 0≤x ∧ x<n ∧ (w.2+2≤x ∨ x+2≤w.2) := by
    dsimp [x];split <;>omega
  have u := pinned (z:=(b.1,x)) m (by geo) (by geo) (by unfold Far; dsimp; omega)
  have v := pinned (z:=(y,x)) m (by geo) (by geo) (by unfold Far; dsimp; omega)
  have f2 := rankTwo yb.1 u.2 v.2
  have r1 := fileTwo xb.1 r u.2
  have r2 := fileTwo xb.1 z.2 v.2
  have neq : q≠b := by
    intro e; have a := m.1; rw [e] at a
    obtain ⟨d,hd,k,hk,eq,_⟩ := a
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Prod.ext_iff] at eq <;> omega
  have ne := z.1
  have nu := u.1
  have nv := v.1
  simp [Prod.ext_iff] at ne nu nv neq
  omega

theorem lastMate {n : ℕ} {w q b : Pt} (st : Start n w q b) (win : Win n 1 w q b)
    (no : ¬DefenseLine q b) :
    ∃ Q, Mate n w Q b ∧ Q ≠ b ∧ DefenseLine q Q ∧ Reach (fun r => r=w ∨ r=b) q Q := by
  obtain ⟨W,Q,m,live,all⟩ := win
  have mate : Mate n W Q b := by
    have none : ¬∃ u, BMove n W Q b u := fun ⟨u,a⟩ => (all u a).2
    exact ⟨live.resolve_right none,none⟩
  have diff := (placed st m).2.2.2.1
  rcases m with km|qm
  · exact (no (km.1 ▸ ray mate.1)).elim
  · exact ⟨Q,qm.1 ▸ mate,diff,Play.queenLine qm.2.2.2.2,qm.2.2.2.2⟩

theorem eastLast {n : ℕ} {w q b : Pt} (hn : 8 ≤ n) (st : Start n w q b)
    (edge : b.1+1=n) (wx : w.1+2=b.1) (qx : q.1+3=b.1)
    (trans : (w.2<b.2 ∧ q.2=b.2+1) ∨ (b.2<w.2 ∧ q.2=b.2-1)) :
    ¬Win n 1 w q b := by
  intro win
  obtain ⟨Q,m,ne,line,path⟩ := lastMate st win (by geo)
  have ow := st.1
  have oq := st.2.1
  unfold OnBoard at ow oq
  have a := pinned (z:=(b.1,b.2+1)) m (by geo) (by geo) (by geo)
  have c := pinned (z:=(b.1,b.2-1)) m (by geo) (by geo) (by geo)
  have d := pinned (z:=(b.1-1,q.2)) m (by geo) (by geo) (by geo)
  have r := ray m.1
  simp [DefenseLine,Prod.ext_iff] at ne line r a c d
  rcases trans with t|t <;> omega

private theorem blocked {q Q w b : Pt} (path : Reach (fun r => r=w ∨ r=b) q Q)
    (x : q.1+2=Q.1) (mx : 2*w.1=q.1+Q.1) (my : 2*w.2=q.2+Q.2) : False := by
  obtain ⟨d,mem,k,hk,eq,clear⟩ := path
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at mem
  have middle := clear 1 (by decide)
  clear clear
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Prod.ext_iff] at eq middle <;> omega

theorem sideLast {n : ℕ} {w q b : Pt} (hn : 8 ≤ n) (st : Start n w q b)
    (edge : b.1+2=n) (wx : w.1+1=b.1) (qx : q.1+2=b.1)
    (trans : (b.2+2 ≤ w.2 ∧ q.2=b.2+3) ∨ (w.2+2 ≤ b.2 ∧ q.2=b.2-3)) :
    ¬Win n 1 w q b := by
  intro win
  obtain ⟨Q,m,ne,line,path⟩ := lastMate st win (by geo)
  have ob := st.2.2.1
  have ow := st.1
  unfold OnBoard at ob ow
  have a := pinned (z:=(b.1+1,b.2)) m (by geo) (by geo) (by geo)
  have c := pinned (z:=(b.1-1,b.2)) m (by geo) (by geo) (by geo)
  have r := ray m.1
  have bound := mateY (by omega) st.2.2.1 m (by omega)
  rcases trans with t|t
  · have d := pinned (z:=(b.1+1,b.2+1)) m (by geo) (by geo) (by geo)
    simp [DefenseLine,Prod.ext_iff] at ne line r a c d
    exact blocked path (by omega) (by omega) (by omega)
  · have d := pinned (z:=(b.1+1,b.2-1)) m (by geo) (by geo) (by geo)
    simp [DefenseLine,Prod.ext_iff] at ne line r a c d
    exact blocked path (by omega) (by omega) (by omega)

/-- With a two-file gap the last move cannot be a discovered check. -/
theorem rimLast {n : ℕ} {w q b : Pt} (hn : 8 ≤ n) (st : Start n w q b)
    (wx : w.1+2 ≤ b.1) (win : Win n 1 w q b) : b.1+1=n ∧ w.1+2=b.1 := by
  obtain ⟨W,Q,m,live,all⟩ := win
  have mate : Mate n W Q b := by
    have none : ¬∃ u, BMove n W Q b u := fun ⟨u,a⟩ => (all u a).2
    exact ⟨live.resolve_right none,none⟩
  have ob := st.2.2.1
  have ow := st.1.1
  by_cases f : W.1+2 ≤ b.1
  · have h := flankX (by omega) ob mate (.inl f)
    rcases m with km|qm
    · have line := ray mate.1
      rw [km.1] at line h
      exact (st.2.2.2.2.2.2.2 (centre_attack_leftBelow line st.2.2.2.2.1.symm
        (.inl (by omega)))).elim
    · rw [qm.1] at h;omega
  have far := (placed st m).2.2.2.2
  rcases m with km|qm
  · have adj := km.2.2.1
    simp [KAdj,abs_le] at adj
    unfold Far at far
    have bound := mateY (by omega) ob mate (by omega)
    have line := ray mate.1
    rw [km.1] at line bound
    have lc := line
    unfold DefenseLine at lc
    exfalso
    apply st.2.2.2.2.2.2.2
    by_cases left : w.1 < q.1
    · exact centre_attack_leftBelow line st.2.2.2.2.1.symm (.inl (by omega))
    by_cases down : w.2 < b.2
    · exact centre_attack_leftBelow line st.2.2.2.2.1.symm (.inr (by omega))
    · exact defense_attack_box line st.2.2.2.2.1.symm (.inr (by omega))
  · rw [qm.1] at f;omega

#print axioms eastLast
end KQKLab.Wall
