import SolRules
-- KBase through flankX, without the separate rule regression tests.
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
namespace KCentral
abbrev Pt := Int × Int
def board (s : Nat) := 4*s+3
def edge (s : Nat) : Int := 4*(s:Int)+2
def ctr (s : Nat) : Int := 2*(s:Int)+1
def sm (b : Pt) := b.1 + b.2
def Far (w b : Pt) : Prop := w.1+2 ≤ b.1 ∨ b.1+2 ≤ w.1 ∨ w.2+2 ≤ b.2 ∨ b.2+2 ≤ w.2
theorem farOf {w b : Pt} (e : w≠b) (a : ¬KAdj w b) : Far w b := by
  simp [KAdj,abs_le,Prod.ext_iff] at e a
  unfold Far; omega
theorem farStart {n : Nat} {w q b : Pt} (st : Start n w q b) : Far w b :=
  farOf st.2.2.2.2.2.1 st.2.2.2.2.2.2.1
theorem black {n : Nat} {w q b z : Pt} (bd : OnBoard n z) (a : KAdj b z)
    (f : Far w z) (safe : z=q ∨ ¬DefenseLine q z) : BMove n w q b z := by
  unfold Far at f
  exact ⟨bd,a,by simp [Prod.ext_iff]; omega,by simp [KAdj,abs_le]; omega,
    safe.imp_right centre_not_attacked⟩
theorem placed {n : Nat} {w q b W Q : Pt} (st : Start n w q b) (m : WMove n w q b W Q) :
    OnBoard n W ∧ OnBoard n Q ∧ W≠Q ∧ Q≠b ∧ Far W b := by
  rcases m with ⟨rfl,o,_,ne,nw,f⟩ | ⟨rfl,o,ne,nb,_⟩
  · exact ⟨o,st.2.1,ne,st.2.2.2.2.1,farOf nw f⟩
  · exact ⟨st.1,o,Ne.symm ne,nb,farStart st⟩
theorem nextStart {n : Nat} {w q b W Q z : Pt} (st : Start n w q b)
    (m : WMove n w q b W Q) (r : BMove n W Q b z) (ne : z≠Q) : Start n W Q z := by
  obtain ⟨wo,qo,d,_,_⟩ := placed st m
  obtain ⟨o,_,e,a,p⟩ := r
  exact ⟨wo,qo,o,d,Ne.symm ne,Ne.symm e,by simp [KAdj,abs_le,Prod.ext_iff] at a ⊢; omega,
    p.resolve_left ne⟩
-- Local re-elaboration of the interior escape lemmas from upstream/Proof/R20Depth.lean.
local macro "geo" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine] <;> omega))

def covers (i h x y : ℤ) : Prop := i-1≤x ∧ x≤i+1 ∧ h-1≤y ∧ y≤h+1

private def ExitPlan (i h u v x y : ℤ) : Prop :=
  ∃ f g, KAdj (x,y) (f,g) ∧ ¬covers i h f g ∧
    ((f,g)=(u,v) ∨ ¬DefenseLine (u,v) (f,g))

private theorem horizontalExit {i h u x y : ℤ} (gap : ¬covers i h x y) (neq : u≠x) :
    ExitPlan i h u y x y := by
  by_cases adj : x-1≤u ∧ u≤x+1
  · let f : ℤ := if x<u then x-1 else x+1
    have e : f+u=2*x := by dsimp [f];split <;> omega
    have a (g : ℤ) (one : g=y-1 ∨ g=y+1) (notGuard : ¬covers i h f g) :
        ExitPlan i h u y x y := ⟨f,g,by geo,notGuard,Or.inr (by geo)⟩
    by_cases top : covers i h f (y-1)
    · by_cases bot : covers i h f (y+1)
      · have take : ¬covers i h u y := by
          intro protect
          unfold covers at top bot protect gap
          exact gap (by omega)
        exact ⟨u,y,by geo,take,Or.inl rfl⟩
      · exact a _ (Or.inr rfl) bot
    · exact a _ (Or.inl rfl) top
  · have a (g : ℤ) (one : g=y-1 ∨ g=y+1) (notGuard : ¬covers i h x g) :
        ExitPlan i h u y x y := ⟨x,g,by geo,notGuard,Or.inr (by geo)⟩
    by_cases top : covers i h x (y-1)
    · apply a _ (Or.inr rfl)
      intro bot
      unfold covers at top bot gap
      exact gap (by omega)
    · exact a _ (Or.inl rfl) top

private theorem diagonalExit {i h u v x y : ℤ} (gap : ¬covers i h x y)
    (_nx : u≠x) (ny : v≠y) (diag : u-x=v-y ∨ u-x=y-v) :
    ExitPlan i h u v x y := by
  let f : ℤ := if x<u then x-1 else x+1
  let g : ℤ := if y<v then y-1 else y+1
  have fx : KAdj (x,y) (f,y) := by dsimp [f]; split <;> geo
  have gy : KAdj (x,y) (x,g) := by dsimp [g]; split <;> geo
  have l1 : ¬DefenseLine (u,v) (f,y) := by dsimp [f];split <;> geo
  have l2 : ¬DefenseLine (u,v) (x,g) := by dsimp [g];split <;> geo
  by_cases big : covers i h f y
  · have no : ¬covers i h x g := by
      intro a
      unfold covers at big gap a
      exact gap (by omega)
    exact ⟨x,g,gy,no,Or.inr l2⟩
  · exact ⟨f,y,fx,big,Or.inr l1⟩

private theorem escapePlan {i h u v x y : ℤ} (gap : ¬covers i h x y)
    (neq : (u,v)≠(x,y)) (line : DefenseLine (u,v) (x,y)) :
    ExitPlan i h u v x y := by
  by_cases horizontal : v=y
  · subst v
    exact horizontalExit gap (by intro e; exact neq (by rw [e]))
  by_cases vertical : u=x
  · subst u
    have gap' : ¬covers h i y x := by unfold covers at *;omega
    obtain ⟨G,F,adj,far,cap|clear⟩ := horizontalExit (u:=v) gap' horizontal
    · exact ⟨F,G,by simp [KAdj,Prod.ext_iff,abs_le] at adj ⊢;omega,
        by unfold covers at *;omega,Or.inl (by simp [Prod.ext_iff] at cap ⊢;omega)⟩
    · exact ⟨F,G,by simp [KAdj,Prod.ext_iff,abs_le] at adj ⊢;omega,
        by unfold covers at *;omega,Or.inr (by simp [DefenseLine] at clear ⊢;omega)⟩
  exact diagonalExit gap vertical horizontal (by simp [DefenseLine] at line;omega)

def depth (n k : ℕ) (b : ℤ×ℤ) : Prop :=
  (k:ℤ)≤b.1 ∧ b.1+(k:ℤ)<n ∧ (k:ℤ)≤b.2 ∧ b.2+(k:ℤ)<n

/-- On a square with eight real neighbors a checking queen cannot
    mate with only a king. Two off-ray neighbors suffice, except that
    a protected opposing pair in the adjacent orthogonal case leaves
    the queen open to capture. -/
theorem interiorCheckEscape {n : ℕ} {i h u v x y : ℤ}
    (_qb : OnBoard n (u,v)) (qn : (u,v)≠(x,y)) (gap : ¬covers i h x y)
    (room : depth n 1 (x,y)) (check : Attacked (i,h) (u,v) (x,y)) :
    ∃ z, BMove n (i,h) (u,v) (x,y) z := by
  have l : DefenseLine (u,v) (x,y) := by
    by_contra no
    exact centre_not_attacked no check
  obtain ⟨f,g,adj,out,good⟩ := escapePlan gap qn l
  have aa := adj
  simp [KAdj,abs_le,Prod.ext_iff] at aa
  unfold depth at room
  unfold covers at out
  have bd : OnBoard n (f,g) := by geo
  exact ⟨(f,g),bd,adj,by geo,by geo,good.imp id (fun a => centre_not_attacked a)⟩


theorem interior {n : Nat} {w q b : Pt} (qo : OnBoard n q) (ne : q ≠ b)
    (far : Far w b) (bd : depth n 1 b) (a : Attacked w q b) :
    ∃ z, BMove n w q b z :=
  interiorCheckEscape qo ne (by unfold Far at far; unfold covers; omega) bd a

def Mate (n : Nat) (w q b : Pt) :=
  Attacked w q b ∧ ¬∃ z, BMove n w q b z

theorem ray {w q b : Pt} (a : Attacked w q b) : DefenseLine q b :=
  Classical.byContradiction (fun h => centre_not_attacked h a)
theorem pinned {n : Nat} {w q b z : Pt} (m : Mate n w q b)
    (o : OnBoard n z) (adj : KAdj b z) (f : Far w z) :
    z≠q ∧ DefenseLine q z := by
  constructor
  · intro eq
    exact m.2 ⟨z,black o adj f (Or.inl eq)⟩
  · by_contra h
    exact m.2 ⟨z,black o adj f (Or.inr h)⟩

theorem fileTwo {q : Pt} {x y t : Int} (side : t=y+1 ∨ t=y-1)
    (a : DefenseLine q (x,y)) (b : DefenseLine q (x,t)) :
    x-1≤q.1 ∧ q.1≤x+1 := by
  simp [DefenseLine] at a b; omega
theorem rankTwo {q : Pt} {x y t : Int} (side : t=x+1 ∨ t=x-1)
    (a : DefenseLine q (x,y)) (b : DefenseLine q (t,y)) :
    y-1≤q.2 ∧ q.2≤y+1 := by
  simp [DefenseLine] at a b; omega

theorem flankX {n : Nat} {w q b : Pt} (hn : 2 ≤ n) (o : OnBoard n b)
    (m : Mate n w q b) (f : w.1+2 ≤ b.1 ∨ b.1+2 ≤ w.1) :
    ((b.1=0 ∨ b.1+1=n) ∧ w.1≤b.1+2 ∧ b.1≤w.1+2) ∧ b.1-1 ≤ q.1 ∧ q.1 ≤ b.1+1 := by
  unfold OnBoard at o
  let y := if b.2+1<n then b.2+1 else b.2-1
  have yb : (y=b.2+1 ∨ y=b.2-1) ∧ 0≤y ∧ y<n := by dsimp [y];split <;>omega
  have z := pinned (z:=(b.1,y)) m (by geo) (by geo) (by unfold Far; dsimp; omega)
  have r := ray m.1
  have atx := fileTwo yb.1 r z.2
  refine ⟨?_,atx⟩
  by_contra hh
  let x := if (w.1<b.1 ∧ b.1+1<n) ∨ b.1=0 then b.1+1 else b.1-1
  have xb : (x=b.1+1 ∨ x=b.1-1) ∧ 0≤x ∧ x<n ∧ (w.1+2≤x ∨ x+2≤w.1) := by
    dsimp [x];split <;>omega
  have u := pinned (z:=(x,b.2)) m (by geo) (by geo) (by unfold Far; dsimp; omega)
  have v := pinned (z:=(x,y)) m (by geo) (by geo) (by unfold Far; dsimp; omega)
  have f2 := fileTwo yb.1 u.2 v.2
  have r1 := rankTwo xb.1 r u.2
  have r2 := rankTwo xb.1 z.2 v.2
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
end KCentral
