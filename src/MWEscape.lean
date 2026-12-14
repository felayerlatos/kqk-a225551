import MWLip

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Seats strip stripEscape black Far)
namespace KQKLab
set_option maxHeartbeats 600000

def Band (n : ℕ) (r : ℤ) (p : Pt) := OnBoard n p ∧ r ≤ p.1

def Pocket (b q : Pt) :=
  (q.1 = b.1-2 ∧ (q.2=b.2+1 ∨ b.2=q.2+1)) ∨
  (q.1 = b.1-1 ∧ (q.2=b.2+2 ∨ b.2=q.2+2)) ∨
  (q.1 = b.1 ∧ (q.2=b.2+2 ∨ b.2=q.2+2))

theorem localCover {n : ℕ} {b q : Pt} {r : ℤ}
    (hn : 4 ≤ n) (ob : OnBoard n b) (ne : q ≠ b) (pos : 0 ≤ r) (room : r+1 ≤ b.1) :
    KAdj b q ∨ Seats b q (Band n r) ∨ ((b.2 = 0 ∨ b.2+1 = n) ∧ Pocket b q) := by
  unfold OnBoard at ob
  by_cases rim : b.2 = 0 ∨ b.2+1 = n
  · rcases rim with top|top
    · have diff : ((q.1-b.1,q.2-b.2):Pt) ≠ (0,0) := by simp [Prod.ext_iff] at ne ⊢;omega
      rcases lipCover _ diff with a|h|e|e|e
      · left; simp [KAdj,Prod.ext_iff,abs_le] at a ⊢; omega
      · right;left
        refine h.map (fun p => (b.1+p.1,b.2+p.2)) (by simp) ?_ ?_ ?_
        · intro u hu; simp [Lip,Band,OnBoard] at hu ⊢;omega
        · intro u v a; simp [KAdj,abs_le,Prod.ext_iff] at a ⊢;omega
        · intro u d; simp [DefenseLine] at d ⊢;omega
      all_goals
        right;right
        refine ⟨.inl top,?_⟩
        simp [Pocket,Prod.ext_iff] at e ⊢;omega
    · have diff : ((q.1-b.1,b.2-q.2):Pt) ≠ (0,0) := by simp [Prod.ext_iff] at ne ⊢;omega
      rcases lipCover _ diff with a|h|e|e|e
      · left; simp [KAdj,Prod.ext_iff,abs_le] at a ⊢; omega
      · right;left
        refine h.map (fun p => (b.1+p.1,b.2-p.2)) (by simp) ?_ ?_ ?_
        · intro u hu; simp [Lip,Band,OnBoard] at hu ⊢;omega
        · intro u v a; simp [KAdj,abs_le,Prod.ext_iff] at a ⊢;omega
        · intro u d; simp [DefenseLine] at d ⊢;omega
      all_goals
        right;right
        refine ⟨.inr top,?_⟩
        simp [Pocket,Prod.ext_iff] at e ⊢;omega
  by_cases up : b.2+2<n
  · have diff : ((q.1-b.1,q.2-b.2):Pt) ≠ (0,0) := by simp [Prod.ext_iff] at ne ⊢;omega
    rcases stripEscape _ diff with a|h
    · left; simp [KAdj,Prod.ext_iff,abs_le] at a ⊢;omega
    · right;left
      refine h.map (fun p => (b.1+p.1,b.2+p.2)) (by simp) ?_ ?_ ?_
      · intro u hu; simp [strip,Band,OnBoard] at hu ⊢;omega
      · intro u v a; simp [KAdj,abs_le,Prod.ext_iff] at a ⊢;omega
      · intro u d; simp [DefenseLine] at d ⊢;omega
  · have diff : ((q.1-b.1,b.2-q.2):Pt) ≠ (0,0) := by simp [Prod.ext_iff] at ne ⊢;omega
    rcases stripEscape _ diff with a|h
    · left; simp [KAdj,Prod.ext_iff,abs_le] at a ⊢;omega
    · right;left
      refine h.map (fun p => (b.1+p.1,b.2-p.2)) (by simp) ?_ ?_ ?_
      · intro u hu; simp [strip,Band,OnBoard] at hu ⊢;omega
      · intro u v a; simp [KAdj,abs_le,Prod.ext_iff] at a ⊢;omega
      · intro u d; simp [DefenseLine] at d ⊢;omega

/-- A single seat farther out is as good as two seats right on the threshold. -/
def Ready (n : ℕ) (r : ℤ) (q b : Pt) : Prop :=
  r+1 ≤ b.1 ∨ (r ≤ b.1 ∧ ¬DefenseLine q b ∧ ∃ v, KAdj b v ∧ Band n r v ∧ ¬DefenseLine q v)

def Reply (n : ℕ) (r : ℤ) (w q b : Pt) : Prop :=
  ∃ u, BMove n w q b u ∧ (u=q ∨ Ready n r q u)

theorem seatReply {n : ℕ} {r : ℤ} {w q b : Pt}
    (far : w.1+2 ≤ r) (s : Seats b q (Band n r)) : Reply n r w q b := by
  obtain ⟨u,v,a,d,⟨o,l⟩,c,e,f⟩ := s
  exact ⟨u,black o a (.inl (by omega)) (.inr e),.inr (.inr ⟨l,e,v,d,c,f⟩)⟩

theorem pocketReply {n : ℕ} {b q w : Pt} {r : ℤ}
    (ob : OnBoard n b) (oq : OnBoard n q) (pos : 0≤r) (far : w.1+2 ≤ r) (room : r+1 ≤ b.1)
    (live : Attacked w q b ∨ ∃ u, BMove n w q b u)
    (rim : b.2=0 ∨ b.2+1=n) (bad : Pocket b q)
    (guard : b.1+1=n → r+1=b.1 → q.1≠b.1) : Reply n r w q b := by
  unfold OnBoard at ob oq
  unfold Pocket at bad
  by_cases east : b.1+1=n
  · by_cases vertical : q.1=b.1
    · have extra : r+2 ≤ b.1 := by have nx := guard east; omega
      apply seatReply far
      refine ⟨(b.1-1,b.2),(b.1-2,q.2+(b.2-q.2)/2),?_,?_,?_,?_,?_,?_⟩ <;>
        simp [KAdj,Prod.ext_iff,abs_le,DefenseLine,Band,OnBoard] <;> omega
    · exfalso
      have clear : ¬DefenseLine q b := by simp [DefenseLine];omega
      obtain ⟨u,ou,adj,_,_,keep⟩ := live.resolve_left (centre_not_attacked clear)
      have ax := adj
      simp [KAdj,abs_le,Prod.ext_iff,OnBoard] at ax ou
      have ne : u≠q := by simp [Prod.ext_iff];omega
      exact keep.resolve_left ne (centre_attack_leftBelow (by simp [DefenseLine];omega) ne (.inl (by omega)))
  · have out : ∃ y : ℤ, 0 ≤ y ∧ y < n ∧ |b.2-y| ≤ 1 ∧ ¬DefenseLine q (b.1+1,y) := by
      by_cases middle : q.1=b.1-1
      · exact ⟨q.2+(b.2-q.2)/2,by simp [DefenseLine,abs_le];omega⟩
      exact ⟨b.2,by simp [DefenseLine];omega⟩
    obtain ⟨y,lo,hi,dist,line⟩ := out
    refine ⟨(b.1+1,y),black ?_ ?_ (.inl ?_) (.inr line),.inr (.inl ?_)⟩ <;>
      simp [OnBoard,KAdj,abs_le,Prod.ext_iff] at * <;> omega

theorem canReply {n : ℕ} {b q w : Pt} {r : ℤ}
    (hn : 4 ≤ n) (ob : OnBoard n b) (ow : OnBoard n w) (oq : OnBoard n q) (ne : q≠b)
    (far : w.1+2 ≤ r) (room : r+1 ≤ b.1)
    (live : Attacked w q b ∨ ∃ u, BMove n w q b u)
    (guard : b.1+1=n → r+1=b.1 → q.1≠b.1) : Reply n r w q b := by
  rcases localCover hn ob ne (by have a := ow.1;omega : 0≤r) room with adj|s|⟨rim,p⟩
  · have t := adj
    simp only [KAdj,abs_le] at t
    exact ⟨q,black oq adj (.inl (by omega)) (.inl rfl),.inl rfl⟩
  · exact seatReply far s
  · exact pocketReply ob oq (by have i:=ow.1;omega) far room live rim p guard

#print axioms canReply
end KQKLab
