import FXLens
import MWFold

open KCentral (Pt sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
open KQKLab.Ridge (shrink)
namespace KQKLab.Crest
set_option maxHeartbeats 700000

private theorem axis {a : ℤ} {z : ℕ} {x v : ℤ} (hz : 3 ≤ z) (_ha : -1 ≤ a)
    (ux : -2-a ≤ x ∧ x ≤ a) (vx : 2-(z:ℤ) ≤ v ∧ v ≤ (z:ℤ)) :
    let t := x+v-trim (a+z-2) (x+v);
    -2 ≤ t ∧ t ≤ 2 ∧ (t=2 → x=a ∧ v=z) ∧ (t= -2 → x= -2-a ∧ v=2-(z:ℤ)) := by
  unfold trim;omega

private theorem clip {x v : ℤ} (sum : x+v = -4) :
    (trim 5 x+trim 5 v ≤ -4 ∨ trim 5 x= -5 ∨ trim 5 v= -5) ∧
    (-4 ≤ trim 5 x+trim 5 v ∨ trim 5 x=5 ∨ trim 5 v=5) := by
  unfold trim;omega

private theorem tip {a : ℤ} {z : ℕ} {U V p P : Pt}
    (hz : 3 ≤ z) (ha : -1 ≤ a) (x : U.1 ≤ a) (y : U.2 ≤ a)
    (lo : -2 ≤ sm U) (hi : sm U ≤ -1) (reg : Clean z V p)
    (matchP : Match4 p P) (px : P.1=1 → p.1=1) (py : P.2=1 → p.2=1) :
    let T := shrink (a+z-2) (plus U V);
    -2 ≤ T.1 ∧ T.1 ≤ 2 ∧
      ((T.1=2 ∨ (T.1= -2 ∧ T.2≠2)) → Rib (snap 5 (sub U V)) P T) := by
  obtain ⟨⟨l,h,vx,xx,vy,yy,gx,gy⟩,exclude,_⟩ := reg
  unfold sm at l h lo hi gx gy
  let T := shrink (a+z-2) (plus U V)
  have cx := axis hz ha (x:=U.1) (by omega) ⟨vx,xx⟩
  have cy := axis hz ha (x:=U.2) (by omega) ⟨vy,yy⟩
  have bound : -2 ≤ T.2 ∧ T.2 ≤ 2 := ⟨cy.1,cy.2.1⟩
  have top : T.2 = 2 → U.2=a ∧ V.2=z := cy.2.2.1
  have bot : T.2 = -2 → U.2= -2-a ∧ V.2=2-(z:ℤ) := cy.2.2.2
  refine ⟨cx.1,cx.2.1,?_⟩
  change (T.1=2 ∨ (T.1= -2 ∧ T.2≠2)) → Rib _ _ T
  rintro (high|⟨low,other⟩)
  · obtain ⟨u,v⟩ := cx.2.2.1 high
    by_cases corner : T.2 = -2
    · obtain ⟨u',v'⟩ := bot corner
      right
      refine ⟨Prod.ext high corner,?_⟩
      have bd := clip (x:=U.1-V.1) (v:=U.2-V.2) (by omega)
      apply decide_eq_true
      refine ⟨bd.1,bd.2,?_,?_⟩
      · intro eq
        have near : Box 4 P := by rw [eq];simp [Box]
        have pp : p=P := by
          rcases matchP with e|f
          · exact e
          · exact (f.2 near).elim
        exact exclude (Prod.ext v v') (pp.trans eq)
      · change trim 5 (U.2-V.2) ≤ 0 ∨ P.2 ≠ 1
        unfold trim;omega
    · have notTop : T.2 ≠ 2 := by intro eq; have := top eq;omega
      refine .inl ⟨by omega,by omega,.inl ⟨high,?_⟩⟩
      have back : U.2+V.2 ≤ 0 → T.2 ≤ 0 := by
        simp [T,shrink,snap,trim];omega
      have total : U.1-V.1+(U.2-V.2) ≤ -3 := by omega
      apply decide_eq_true
      simp [snap,trim,Prod.ext_iff];omega
  · have botX := cx.2.2.2 low
    have notBot : T.2 ≠ -2 := by intro eq;have := bot eq;omega
    refine .inl ⟨by omega,by omega,.inr ⟨low,?_⟩⟩
    apply decide_eq_true
    simp [snap,trim];omega

theorem squeeze {a : ℤ} {z : ℕ} {U V p P : Pt} (hz : 3 ≤ z) (ha : -1 ≤ a)
    (x : U.1 ≤ a) (y : U.2 ≤ a) (lo : -2 ≤ sm U) (hi : sm U ≤ -1)
    (reg : Clean z V p) (rep : LikeQ p P) :
    Demand (snap 5 (sub U V)) P (Ridge.shrink (a+z-2) (plus U V)) := by
  have rev : Clean z (flip V) (flip p) := by
    simp [Clean,Ridge.Regular,sm,Launch.flip,Prod.ext_iff] at reg ⊢;omega
  have matchR : Match4 (flip p) (flip P) := by
    have h := rep.1
    simp [Match4,Box,Prod.ext_iff,Launch.flip] at h ⊢;omega
  obtain ⟨lx,hx,ex⟩ := tip hz ha x y lo hi reg rep.1 rep.2.2.1.mpr rep.2.2.2.mpr
  obtain ⟨ly,hy,ey⟩ := tip (U:=flip U) hz ha y x
    (by simp [sm] at lo ⊢;omega) (by simp [sm] at hi ⊢;omega)
    rev matchR rep.2.2.2.mpr rep.2.2.1.mpr
  let T := shrink (a+z-2) (plus U V)
  change -2 ≤ T.1 at lx
  change T.1 ≤ 2 at hx
  change -2 ≤ T.2 at ly
  change T.2 ≤ 2 at hy
  by_cases a : T.1=2 ∨ (T.1= -2 ∧ T.2≠2)
  · exact .inr (.inl (ex a))
  by_cases b : T.2=2 ∨ (T.2= -2 ∧ T.1≠2)
  · exact .inr (.inr (ey b))
  left
  change Box 1 T
  unfold Box;omega

#print axioms squeeze
end KQKLab.Crest
