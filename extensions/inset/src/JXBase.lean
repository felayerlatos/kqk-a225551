import JXFrame
import HXMotion
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

/-! Relative mobility masks. Kings and queen are offset by six; 13 usable
entries plus a sentinel digit, first queen x/y then white king x/y. -/
abbrev lane (v : Pt) : ℤ := v.1 + 14*v.2
def addr (w q : Pt) : ℤ := lane q + 90 + 196*(lane w+90)
def pick (m : ℕ) (w q : Pt) : Prop := bit m (addr w q)
def Pairs (w q : Pt) : Prop := Box 6 w ∧ Box 6 q
def Padded (w q : Pt) : Prop := Box 7 w ∧ Box 7 q
def Trim (m : ℕ) : Prop := ∀ w q, Padded w q → pick m w q → Pairs w q

def stripe (l h : ℤ) (j t : ℕ) :=
  (stretch j t (h-l+1).toNat) <<< (j*(l+6).toNat)
def panel (l u : Pt) (j t : ℕ) :=
  stripe l.2 u.2 (j*14) (stripe l.1 u.1 j t)
def together (l u p r : Pt) :=
  panel l u 196 (panel p r 1 1)
abbrev low : Pt := (-6,-6)
abbrev high : Pt := (6,6)
def all := together low high low high
def twins := panel low high 197 1
def ks (l u : Pt) := together l u low high
def qs (l u : Pt) := together low high l u
def Inner (l p u : Pt) : Prop := l.1≤p.1 ∧ p.1≤u.1 ∧ l.2≤p.2 ∧ p.2≤u.2

theorem pOr {w q : Pt} {a b : ℕ} :
    pick (a ||| b) w q ↔ pick a w q ∨ pick b w q := bit_or
theorem pAnd {w q : Pt} {a b : ℕ} :
    pick (a &&& b) w q ↔ pick a w q ∧ pick b w q := bit_and
theorem pDiff {w q : Pt} {a b : ℕ} :
    pick (diff a b) w q ↔ pick a w q ∧ ¬ pick b w q := bit_diff

theorem pad_of {w q : Pt} (a : Pairs w q) : Padded w q := by
  simp [Pairs,Padded,Box] at *;omega
theorem addr_pos {w q : Pt} (a : Pairs w q) : 0 ≤ addr w q := by
  simp [Pairs,Box,addr,lane] at *;omega

set_option maxHeartbeats 1000000
private theorem row {i l h : ℤ} {j t : ℕ} (lo : -6 ≤ l) :
    bit (stripe l h j t) i ↔
    ∃ x : ℤ, l ≤ x ∧ x ≤ h ∧ bit t (i-j*(x+6)) := by
  unfold stripe
  rw [bit_lift,bit_stretch,Nat.cast_mul,
    Int.toNat_of_nonneg (show 0≤l+6 by omega)]
  constructor
  · rintro ⟨x,p,v,b⟩
    refine ⟨l+x,by omega,by omega,?_⟩
    rw [show l+x+6=l+6+x by omega,Int.mul_add,←Int.sub_sub];exact b
  · rintro ⟨x,p,v,b⟩
    refine ⟨x-l,by omega,by omega,?_⟩
    rw [Int.sub_sub,←Int.mul_add,show l+6+(x-l)=x+6 by omega]
    exact b

private theorem panel_ok {i : ℤ} {l u : Pt} {j t : ℕ} (lx : -6 ≤ l.1) (ly : -6 ≤ l.2) :
    bit (panel l u j t) i ↔
      ∃ p : Pt, Inner l p u ∧ bit t (i-j*(lane p+90)) := by
  unfold panel
  simp only [row ly,row lx,Nat.cast_mul,Nat.cast_ofNat]
  have e (x y : ℤ) : i-j*14*(y+6)-j*(x+6) = i-j*(lane (x,y)+90) := by
    rw [Int.sub_sub,Int.mul_assoc,←Int.mul_add]
    simp only [lane];rw [show 14*(y+6)+(x+6)=x+14*y+90 by omega]
  constructor
  · rintro ⟨y,y1,y2,x,x1,x2,b⟩
    exact ⟨(x,y),⟨x1,x2,y1,y2⟩,by rw [←e];exact b⟩
  · rintro ⟨⟨x,y⟩,⟨x1,x2,y1,y2⟩,b⟩
    exact ⟨y,y1,y2,x,x1,x2,by rw [e];exact b⟩

private theorem distinct {w q u p : Pt} (pd : Padded w q) (v : Pairs u p)
    (e : addr w q=addr u p) : w=u ∧ q=p := by
  simp only [Padded,Pairs,Box,addr,lane] at pd v e
  simp only [Prod.ext_iff];omega

theorem together_ok {w q l u p r : Pt} (pd : Padded w q)
    (sl : Box 6 l) (su : Box 6 u) (sp : Box 6 p) (sr : Box 6 r) :
    pick (together l u p r) w q ↔ Inner l w u ∧ Inner p q r := by
  unfold pick together
  simp only [panel_ok sl.1 sl.2.2.1,panel_ok sp.1 sp.2.2.1,
    bit_unit,Nat.cast_ofNat,Nat.cast_one,Int.one_mul]
  constructor
  · rintro ⟨W,bw,Q,bq,e⟩
    have r : Pairs W Q := by simp only [Box,Inner,Pairs] at *;omega
    obtain ⟨rfl,rfl⟩ := distinct pd r (by unfold addr at *;omega)
    exact ⟨bw,bq⟩
  · rintro ⟨bw,bq⟩
    exact ⟨w,bw,q,bq,by unfold addr;omega⟩

theorem all_ok {w q : Pt} (pd : Padded w q) : pick all w q ↔ Pairs w q :=
  together_ok pd (by simp [Box]) (by simp [Box]) (by simp [Box]) (by simp [Box])

theorem twins_ok {w q : Pt} (pd : Padded w q) : pick twins w q ↔ Pairs w q ∧ w=q := by
  unfold pick twins
  simp only [panel_ok (l:=low) (by decide) (by decide),bit_unit,Nat.cast_ofNat]
  constructor
  · rintro ⟨v,b,e⟩
    obtain ⟨rfl,rfl⟩ := distinct pd (show Pairs v v from ⟨b,b⟩) (by unfold addr at *;omega)
    exact ⟨⟨b,b⟩,rfl⟩
  · rintro ⟨⟨b,_⟩,rfl⟩
    exact ⟨w,b,by unfold addr;omega⟩

#print axioms together_ok
#print axioms twins_ok
end KQKLab.Push
