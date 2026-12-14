import KBase

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared OMA.S_oeis_a225551.KnightRun
open KCentral (Pt Far black)
namespace KQKLab.Push
set_option maxHeartbeats 700000

local macro "geo" : tactic =>
  `(tactic| (simp [KAdj,abs_le,Prod.ext_iff,OnBoard,Far,DefenseLine] <;> omega))

private theorem oneFile {n : ℕ} {i h y : ℤ} {v : Pt} (king : 3 ≤ h)
    (step : y=0 ∨ y=1) (move : BMove n (i,h) (1,3) (0,y) v) :
    v=(0,1-y) := by
  obtain ⟨x,t⟩ := v
  obtain ⟨bd,adj,_,_,safe⟩ := move
  simp [OnBoard,KAdj,abs_le,Prod.ext_iff] at bd adj
  have clear := safe.resolve_left (by geo)
  have zero : x=0 := by
    by_contra no
    apply clear
    refine ⟨(0,-1),by decide,(3-t).toNat,by omega,?_,?_⟩
    · simp [Prod.ext_iff];omega
    · intro j hj lt
      simp [Prod.ext_iff];omega
  have low : t≠2 := by
    intro two
    apply clear
    refine ⟨(-1,-1),by decide,1,by decide,?_,?_⟩
    · simp [Prod.ext_iff];omega
    · intro j hj lt;omega
  geo

private theorem upright {n k : ℕ} {i h : ℤ} (hn : 9 ≤ n)
    (bd : 0≤i ∧ i<n ∧ 4≤h ∧ h<n) (clock : i+3 ≤ (k:ℤ) ∧ h+3 ≤ (k:ℤ)) :
    Win n k (i,h) (1,2) (0,0) := by
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, k=r+3 := ⟨k-3,by omega⟩
  have mv : WMove n (i,h) (1,2) (0,0) (i,h) (1,3) := by
    refine .inr ⟨rfl,by geo,by geo,by geo,(0,1),by decide,1,by decide,by decide,?_⟩
    intro j hj lt;omega
  have leg : BMove n (i,h) (1,3) (0,0) (0,1) :=
    black (by geo) (by geo) (by geo) (.inr (by geo))
  refine ⟨_,_,mv,.inr ⟨_,leg⟩,?_⟩
  intro v reply
  have eq : v=(0,1) := oneFile (by omega) (.inl rfl) reply
  subst v
  -- Moving diagonally when i=1 avoids landing on the queen at h=4.
  let a := if i=1 then (0:ℤ) else i
  have bank : 0≤a ∧ a<n ∧ a≠1 ∧ a≤r ∧ i-1≤a ∧ a≤i+1 := by
    dsimp [a];split <;> omega
  have king : WMove n (i,h) (1,3) (0,1) (a,h-1) (1,3) := .inl (by geo)
  have leg' : BMove n (a,h-1) (1,3) (0,1) (0,0) :=
    black (by geo) (by geo) (by geo) (.inr (by geo))
  refine ⟨by decide,_,_,king,.inr ⟨_,leg'⟩,?_⟩
  intro u reply'
  have back : u=(0,0) := oneFile (by omega) (.inr rfl) reply'
  subst u
  exact ⟨by decide,CentralRail.edgeSeal a (h-1) 1 0 (by omega) (by omega)⟩

private theorem tall {n k : ℕ} {i h x y : ℤ} (hn : 9 ≤ n)
    (bd : 0≤i ∧ i<n ∧ 4≤h ∧ h<n) (clock : i+3 ≤ (k:ℤ) ∧ h+3 ≤ (k:ℤ))
    (kn : (x=1 ∧ y=2) ∨ (x=2 ∧ y=1)) : Win n k (i,h) (x,y) (0,0) := by
  rcases kn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact upright hn bd clock
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, k=r+1 := ⟨k-1,by omega⟩
  have mv : WMove n (i,h) (2,1) (0,0) (i,h) (3,1) := by
    refine .inr ⟨rfl,by geo,by geo,by geo,(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj lt;omega
  exact EdgeDeadline.landOnRail mv (by omega) (by omega) (by intro f _;omega)

open DeepArrival.FileMirror in
private theorem foldX {n k : ℕ} {i h x y u v : ℤ} (edge : u=0 ∨ u+1=n)
    (bd : 0≤i ∧ i<n ∧ 0≤x ∧ x<n)
    (win : Win n k (|i-u|,h) (|x-u|,y) (0,v)) : Win n k (i,h) (x,y) (u,v) := by
  rcases edge with rfl|e
  · simpa [abs_of_nonneg bd.1,abs_of_nonneg bd.2.2.1] using win
  · rw [abs_of_nonpos (show i-u≤0 by omega),abs_of_nonpos (show x-u≤0 by omega)] at win
    have a : rot n (-(i-u),h)=(i,h) := by simp [rot];omega
    have c : rot n (-(x-u),y)=(x,y) := by simp [rot];omega
    have d : rot n (0,v)=(u,v) := by simp [rot];omega
    simpa only [a,c,d] using rotateWin win

theorem corner_win {n k : ℕ} {w q b : Pt} (hn : 9 ≤ n) (st : Start n w q b)
    (far : 4 ≤ |w.1-b.1| ∨ 4 ≤ |w.2-b.2|)
    (edge : (b.1=0 ∨ b.1+1=n) ∧ (b.2=0 ∨ b.2+1=n))
    (kn : (|q.1-b.1|=1 ∧ |q.2-b.2|=2) ∨ (|q.1-b.1|=2 ∧ |q.2-b.2|=1))
    (clock : |w.1-b.1|+3 ≤ (k:ℤ) ∧ |w.2-b.2|+3 ≤ (k:ℤ)) : Win n k w q b := by
  obtain ⟨ow,oq,ob,_⟩ := st
  unfold OnBoard at ow oq ob
  apply foldX edge.1 (by omega)
  apply swapWin (w:=(w.2,|w.1-b.1|)) (q:=(q.2,|q.1-b.1|)) (b:=(b.2,0))
  apply foldX edge.2 (by omega)
  have bx : |w.1-b.1| ≤ (n:ℤ)-1 := abs_le.mpr (by omega)
  have by' : |w.2-b.2| ≤ (n:ℤ)-1 := abs_le.mpr (by omega)
  have zx := abs_nonneg (w.1-b.1)
  have zy := abs_nonneg (w.2-b.2)
  rcases far with f|f
  · exact tall hn (by omega) (by omega) (by omega)
  · exact swapWin (tall hn (by omega) clock kn)

example : Win 9 7 (4,1) (2,1) (0,0) := by
  apply corner_win (by decide) _ (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,centre_not_attacked ?_⟩ <;> geo

#print axioms corner_win
end KQKLab.Push
