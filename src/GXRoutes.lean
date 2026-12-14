import GXRemote

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest
set_option maxHeartbeats 5000000

set_option maxRecDepth 4096

private def works (z : ℕ) (c : ℤ) (V Q : Pt) : Bool :=
  V == Q || (z == 0 && small 6 Q && sm Q != -1) ||
  (z == 0 && c == 1 && V == (0,1) && Q.2 == 1) ||
  (z == 2 && ((V == (2,-1) && Q == (4,0)) || (V == (-1,2) && Q == (0,4)))) ||
  (nextTo V Q && decide (0 ≤ sm Q)) ||
  KQKLab.Tile.dirs.any fun d =>
    let u := plus V d
    dry (z+1) c u Q && KQKLab.Tile.dirs.any fun e => dry (z+1) (1-c) (plus u e) Q

private theorem moved {V d : Pt} (hd : d ∈ KQKLab.Tile.dirs) : KAdj V (plus V d) := by
  have a := from_dirs hd
  simp [KAdj,abs_le,Prod.ext_iff] at a ⊢;omega


private def branch (z : ℕ) (c : ℤ) (V : Pt) : Bool :=
  !bay z c V || targets.all (works z c V)
private def level (z : ℕ) (c : ℤ) : Bool := (region 3).all (branch z c)

private theorem a0 : level 0 0 = true := by decide +kernel
private theorem a1 : level 0 1 = true := by decide +kernel
private theorem b0 : level 1 0 = true := by decide +kernel
private theorem b1 : level 1 1 = true := by decide +kernel
private theorem c0 : level 2 0 = true := by decide +kernel
private theorem c1 : level 2 1 = true := by decide +kernel


private theorem narrowCase {Q : Pt} (y : Q.2=1) (x : Q.1 ≤ -8 ∨ Q.1= -2)
    (first : ¬Box 6 Q ∨ sm Q = -1) : Change 0 1 (0,1) Q := by
  have mask : (!small 6 Q || sm Q == -1) = true := by
    simp only [Bool.or_eq_true,Bool.not_eq_true',←Bool.not_eq_true,small_ok,beq_iff_eq]
    exact first
  have a : ¬DefenseLine Q (1,2) := by simp [DefenseLine];omega
  have b : ¬DefenseLine Q (0,2) := by simp [DefenseLine];omega
  have n : narrow 1 (1,2) Q = true := by simp [narrow,y,x]
  have m : narrow (1-1) (0,2) Q = true := by simp [narrow,y,x]
  refine .inr ⟨(1,2),(0,2),by unfold KAdj;decide,by unfold KAdj;decide,?_,?_⟩
  · have h : bay 1 1 (1,2) = true := by decide
    simp only [park,h,off a,mask,n,if_true,Bool.or_true]; rfl
  · have h : bay 1 (1-1) (0,2) = true := by decide
    simp only [park,h,off b,mask,m,if_true,Bool.or_true]; rfl

private theorem hole {V q Q : Pt} (secondQ : second V q = true) (line : DefenseLine q Q)
    (hit : (V=(2,-1) ∧ Q=(4,0)) ∨ (V=(-1,2) ∧ Q=(0,4))) : False := by
  simp only [second,secondSide,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,Prod.ext_iff] at secondQ
  simp [DefenseLine,Prod.ext_iff] at hit line
  omega

theorem shifts : Shifts := by
  intro z c V q Q hz lc hc ber neq start two
  have ok : level z c = true := by
    rcases (show z=0 ∨ z=1 ∨ z=2 by omega) with rfl|rfl|rfl <;>
      rcases (show c=0 ∨ c=1 by omega) with rfl|rfl
    exact a0
    exact a1
    exact b0
    exact b1
    exact c0
    exact c1
  have box := (bay_box ber).1
  have l := List.all_eq_true.mp ok V (region_ok.mpr box)
  simp only [branch,ber,Bool.not_true,Bool.false_or] at l
  obtain ⟨R,r,rep⟩ := representative Q
  have t := List.all_eq_true.mp l R r
  simp only [works,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,small_ok,
    next_ok,decide_eq_true_eq,List.any_eq_true] at t
  have close (near : Box 6 R) : Q=R := by
    rcases rep with same|far
    · exact same
    · have remote := far.2.1
      unfold Box at near remote;omega
  rcases t with ((((e|⟨⟨h,b⟩,n⟩)|⟨⟨⟨rfl,rfl⟩,rfl⟩,y⟩)|⟨h,hit⟩)|a)|⟨d,dir,yes,e,step,other⟩
  · exact (neq ((close (by rw [←e];unfold Box at box ⊢;omega)).trans e.symm)).elim
  · have eq := close b
    subst Q
    exact (n ((start h).1.resolve_left (not_not.mpr b))).elim
  · have yq : Q.2=1 := by
      rcases rep with rfl|far
      · exact y
      · exact ((far.2.2.2 1 (by decide) (by decide)).2).mpr y
    exact narrowCase yq ((start rfl).2 yq) (start rfl).1
  · have eq := close (by rcases hit with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [Box])
    subst Q
    exact (hole (two h).1 (two h).2 hit).elim
  · have eq := close (by have adj := a.1; simp [Box,KAdj,abs_le] at adj box ⊢;omega)
    subst Q
    exact .inl a
  · have mask : z+1=1 → ¬Box 6 Q ∨ sm Q = -1 := fun h => (start (by omega)).1
    exact .inr ⟨_,_,moved dir,moved step,dryPark rep mask yes,dryPark rep mask other⟩

#print axioms shifts
end KQKLab.Crest
