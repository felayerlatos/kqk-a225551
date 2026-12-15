import JXFrame

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt)
open KQKLab.Local
namespace KQKLab.Push
set_option maxHeartbeats 500000

private def insideSegment (a t r : ℤ) : Prop :=
  (a < r ∧ r < t) ∨ (t < r ∧ r < a)

/-- On a file the blockers are exactly the squares strictly between
the endpoints, in either direction. Neither endpoint is tested. -/
private theorem vertical {f : Pt → Prop} {x y t : ℤ} :
    Reach f (x,y) (x,t) ↔ y ≠ t ∧ ∀ r, f (x,r) → ¬insideSegment y t r := by
  constructor
  · rintro ⟨d,mem,k,pos,eq,clear⟩
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Prod.ext_iff] at eq <;> try omega
    · refine ⟨by omega,?_⟩
      intro r block between
      unfold insideSegment at between
      have no := clear (r-y).toNat (by omega) (by omega)
      apply no
      have e : y+((r-y).toNat:ℤ) = r := by omega
      simpa only [mul_zero,add_zero,mul_one,e] using block
    · refine ⟨by omega,?_⟩
      intro r block between
      unfold insideSegment at between
      have no := clear (y-r).toNat (by omega) (by omega)
      apply no
      have e : y+ -((y-r).toNat:ℤ) = r := by omega
      simpa only [mul_zero,add_zero,mul_neg_one,e] using block
  · rintro ⟨ne,free⟩
    by_cases up : y<t
    · refine ⟨(0,1),by decide,(t-y).toNat,by omega,?_,?_⟩
      · simp;omega
      · intro j lo hi block
        simp only [mul_zero,add_zero,mul_one] at block
        exact free _ block (.inl (by omega))
    · refine ⟨(0,-1),by decide,(y-t).toNat,by omega,?_,?_⟩
      · simp;omega
      · intro j lo hi block
        simp only [mul_zero,add_zero,mul_neg_one] at block
        exact free _ block (.inr (by omega))

private theorem swapPath {f : Pt → Prop} {q p : Pt} (path : Reach f q p) :
    Reach (fun x => f x.swap) q.swap p.swap := by
  obtain ⟨d,mem,k,pos,eq,free⟩ := path
  have ds : d.swap ∈ dirs := by
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact ⟨_,ds,k,pos,congrArg Prod.swap eq,free⟩

/-- A translated file outside the core has no blockers. If the file is
unchanged, clipping the source preserves betweenness for every blocker. -/
private theorem verticalCrop {f : Pt → Prop} {x y t : ℤ}
    (bounded : ∀ z, f z → Box 5 z) (ht : mid t) :
    Reach f (sat x,sat y) (sat x,t) ↔ Reach f (x,y) (x,t) := by
  rw [vertical,vertical]
  unfold mid at ht
  have eq : sat y ≠ t ↔ y ≠ t := by unfold sat;omega
  rw [eq]
  apply and_congr_right
  intro _
  constructor
  · intro free r block between
    have bd := bounded _ block
    simp [Box] at bd
    have same : sat x=x := by unfold sat;omega
    rw [same] at free
    apply free r block
    unfold insideSegment at between ⊢
    unfold sat;omega
  · intro free r block between
    have bd := bounded _ block
    simp [Box,sat] at bd
    have same : sat x=x := by unfold sat;omega
    rw [same] at block
    apply free r block
    unfold insideSegment sat at between
    unfold insideSegment;omega

private theorem horizontalCrop {f : Pt → Prop} {x y t : ℤ}
    (bounded : ∀ z, f z → Box 5 z) (ht : mid t) :
    Reach f (sat x,sat y) (t,sat y) ↔ Reach f (x,y) (t,y) := by
  have bd : ∀ z : Pt, f z.swap → Box 5 z := by
    intro z hit
    have h := bounded _ hit
    exact ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩
  have eq := verticalCrop (f:=fun z => f z.swap) (x:=y) (y:=x) bd ht
  exact ⟨fun h => swapPath (eq.mp (swapPath h)),fun h => swapPath (eq.mpr (swapPath h))⟩

private theorem coreEq {q : Pt} (bd : Box 5 (crop q)) : crop q = q := by
  simp [Box,crop,sat,Prod.ext_iff] at bd ⊢;omega

theorem crop_attack {w q v : Pt} (bw : Box 5 w) (bv : Box 1 v)
    (axis : Box 5 (crop q) ∨ Axis (crop q) v) :
    Attacked w (crop q) v ↔ Attacked w q v := by
  have bound : ∀ z : Pt, z=w → Box 5 z := by rintro _ rfl;exact bw
  rcases axis with bd|col|row
  · rw [coreEq bd]
  · have e : sat q.1 = q.1 := by
      simp [crop,sat,Box] at col bv;unfold sat;omega
    have eq := verticalCrop (f:=fun z => z=w) (x:=q.1) (y:=q.2) (t:=v.2)
      bound (by unfold Box at bv;unfold mid;omega)
    have dst : (sat q.1,v.2) = v := Prod.ext col rfl
    rw [dst,show (q.1,v.2)=v by rw [←e];exact dst] at eq
    exact eq
  · have e : sat q.2 = q.2 := by
      simp [crop,sat,Box] at row bv;unfold sat;omega
    have eq := horizontalCrop (f:=fun z => z=w) (x:=q.1) (y:=q.2) (t:=v.1)
      bound (by unfold Box at bv;unfold mid;omega)
    have dst : (v.1,sat q.2) = v := Prod.ext rfl row
    rw [dst,show (v.1,q.2)=v by rw [←e];exact dst] at eq
    exact eq

theorem strip_attack {w q v : Pt} (bw : Box 5 w) (bv : Box 1 v)
    (cut : Box 5 (crop q) ∨ Strip (crop q)) :
    Attacked w (crop q) v ↔ Attacked w q v := by
  by_cases axis : Box 5 (crop q) ∨ Axis (crop q) v
  · exact crop_attack bw bv axis
  have clear : ¬DefenseLine (crop q) v ∧ ¬DefenseLine q v := by
    simp [crop,Strip,sat,Box,Axis,DefenseLine] at cut axis bv ⊢;omega
  exact iff_of_false (centre_not_attacked clear.1) (centre_not_attacked clear.2)

theorem crop_reach {w q p : Pt} (bw : Box 5 w) (bp : Box 6 p)
    (compat : Compatible q p)
    (reach : Reach (fun z => z=w ∨ z=O) (crop q) p) :
    Reach (fun z => z=w ∨ z=O) q (expand q p) := by
  have bd : ∀ z : Pt, (z=w ∨ z=O) → Box 5 z := by
    rintro _ (rfl|rfl)
    · exact bw
    · simp [Box]
  rcases compat with ⟨col,ht⟩|⟨row,ht⟩|⟨inside,_⟩
  · have eq : expand q p = (q.1,p.2) := by
      simp [expand,col]
      simp [mid,Box,crop,sat] at ht bp ⊢;omega
    rw [eq]
    apply (verticalCrop bd ht).mp
    have dst : (sat q.1,p.2)=p := Prod.ext col rfl
    rw [dst]
    exact reach
  · have eq : expand q p = (p.1,q.2) := by
      simp [expand,row]
      simp [mid,Box,crop,sat] at ht bp ⊢;omega
    rw [eq]
    apply (horizontalCrop bd ht).mp
    have dst : (p.1,sat q.2)=p := Prod.ext rfl row
    rw [dst]
    exact reach
  · have e := coreEq inside
    have dst : expand q p=p := by simp [expand,e,Prod.ext_iff]
    rw [dst]
    rwa [e] at reach

#print axioms crop_attack
#print axioms strip_attack
#print axioms crop_reach
end KQKLab.Push
