import LXHorizon
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

/-- Request all legal queens in a given set, or check a specific move. -/
def ticket (w x : Pt) (c : ℤ) (r : ℕ) (m : ℕ) :=
  limited (strict &&& ks w w &&& m) (horizon x c r)
def spot (m : ℕ) (w q : Pt) := m.testBit (addr w q).toNat
def dotQ (q : Pt) := qs q q

theorem insideQ {w q b : Pt} (a : Box 6 (sub w b)) :
    LocalBit all w q b := by
  have on : Pairs (sub w b) (crop (sub q b)) := ⟨a,crop_in _⟩
  exact (all_ok (pad_of on)).mpr on

theorem on_dot {w q b p : Pt} (a : Box 6 (sub w b)) (e : crop (sub q b)=p) :
    LocalBit (dotQ p) w q b := by
  subst p
  have on : Pairs (sub w b) (crop (sub q b)) := ⟨a,crop_in _⟩
  exact (areaQ (pad_of on) on.2 on.2).mpr ⟨on,by simp [Inner]⟩

theorem at_dot {w q b p : Pt} (a : Box 6 (sub w b)) (h : Box 6 p)
    (hit : LocalBit (dotQ p) w q b) : crop (sub q b)=p := by
  have on : Pairs (sub w b) (crop (sub q b)) := ⟨a,crop_in _⟩
  have u := ((areaQ (pad_of on) h h).mp hit).2
  simp only [Inner,Prod.ext_iff] at u ⊢;omega

theorem atSpot {w q b u p : Pt} {m : ℕ} (a : Box 6 (sub w b))
    (wk : sub w b=u) (eq : crop (sub q b)=p)
    (h : spot m u p=true) : LocalBit m w q b := by
  refine ⟨addr_pos ⟨a,crop_in _⟩,?_⟩
  rw [wk,eq];exact h

theorem redeem {n k r m : ℕ} {x u b w q : Pt} {c : ℤ} (hn : 18≤n)
    (st : Start n w q b) (X : doubled n b=x) (box : Box 19 x)
    (lo : -12+r≤c) (budget : (n:ℤ)-1+c≤k) (bw : Box 5 (sub w b))
    (wk : sub w b=u) (bit : LocalBit m w q b)
    (ok : ticket u x c r m=true) : Win n k w q b := by
  subst u
  have on : Pairs (sub w b) (crop (sub q b)) := ⟨five_six bw,crop_in _⟩
  refine atHorizon hn st X box lo budget (five_six bw) (included ok ?_)
  exact pAnd.mpr ⟨pAnd.mpr ⟨strict_enter st bw,
    (areaK (pad_of on) on.1 on.1).mpr ⟨on,by simp [Inner]⟩⟩,bit⟩

def ring2 : List Pt :=
  [(-2,-2),(-2,-1),(-2,0),(-2,1),(-2,2),
   (2,-2),(2,-1),(2,0),(2,1),(2,2),
   (-1,-2),(0,-2),(1,-2),(-1,2),(0,2),(1,2)]

theorem mem_ring {n : ℕ} {w q b : Pt} (st : Start n w q b)
    (box : Box 2 (sub w b)) : sub w b∈ring2 := by
  have sep := KCentral.farStart st
  have disj {x : ℤ} (a : -2≤x) (b : x≤2) :
      x= -2 ∨ x= -1 ∨ x=0 ∨ x=1 ∨ x=2 := by omega
  have far : Far (sub w b) O := by simp only [Far] at sep ⊢;omega
  generalize sub w b = p at far box ⊢
  obtain ⟨x,y⟩ := p
  revert far
  rcases disj box.1 box.2.1 with ex|ex|ex|ex|ex <;>
    rcases disj box.2.2.1 box.2.2.2 with ey|ey|ey|ey|ey <;>
    simp only at ex ey <;> subst x <;> subst y <;>
    unfold Far <;> decide

def flags : List ℤ := [0,1]
theorem mem_flags {e : ℤ} (be : 0≤e ∧ e≤1) : e∈flags := by
  simp only [flags,List.mem_cons,List.not_mem_nil,or_false];omega

/-- X calculated from the centered white king u and the king gap w. -/
def locate (e : ℤ) (u w : Pt) : Pt := (2*(u.1-w.1)-e,2*(u.2-w.2)-e)
theorem located {n : ℕ} {L e : ℤ} {w b u : Pt}
    (ln : (n:ℤ)-1=2*L+e) (atU : sub w (L,L)=u) :
    doubled n b = locate e u (sub w b) := by
  simp only [doubled,locate,Prod.ext_iff] at *;omega

#print axioms redeem
#print axioms mem_ring
end KQKLab.Push
