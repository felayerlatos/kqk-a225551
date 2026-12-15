import JXRay
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

set_option maxHeartbeats 900000

theorem crop_in (q : Pt) : Box 6 (crop q) := by simp [Box,crop,sat]

theorem crop_eq {p : Pt} (h : Box 5 (crop p)) : crop p=p := by
  simp only [Box,crop,sat,Prod.ext_iff] at *;omega

theorem shrink {p : Pt} (h : Box 5 p) : crop p=p := by
  simp only [Box,crop,sat,Prod.ext_iff] at *;omega

theorem crop_near {p d : Pt} (h : Box 5 d) : crop p=d ↔ p=d := by
  constructor
  · intro eq;have u := crop_eq (p:=p) (eq.symm ▸ h)
    exact u.symm.trans eq
  · rintro rfl;exact shrink h

private theorem follow {x t : ℤ} (unit : -1≤t ∧ t≤1) :
    ((t=0 ∨ sat x ≠ -6*t) ∧ sat (x-t) = sat x-t) ∨
    (t≠0 ∧ ¬mid (sat x) ∧ sat (x-t)=sat x) := by
  unfold mid sat;omega

theorem okX_at {w q : Pt} {t : ℤ} (on : Pairs w q) (unit : -1≤t ∧ t≤1) :
    pick (okX t) w q ↔ t=0 ∨ q.1 ≠ -6*t := by
  unfold okX
  split
  next h => simp [all_ok (pad_of on), on, h]
  next h =>
    rw [pDiff,all_ok (pad_of on),onLine,areaQ (pad_of on)
      (by simp [Box];omega) (by simp [Box];omega)]
    simp only [Inner,Pairs,Box] at on ⊢;omega

theorem okY_at {w q : Pt} {t : ℤ} (on : Pairs w q) (unit : -1≤t ∧ t≤1) :
    pick (okY t) w q ↔ t=0 ∨ q.2 ≠ -6*t := by
  unfold okY
  split
  next h => simp [all_ok (pad_of on), on, h]
  next h =>
    rw [pDiff,all_ok (pad_of on),onRank,areaQ (pad_of on)
      (by simp [Box];omega) (by simp [Box];omega)]
    simp only [Inner,Pairs,Box] at on ⊢;omega

private theorem miss {a g : ℕ} {w q d : Pt} {j : ℤ}
    (on : Pairs w (crop q)) (p : pick g w (crop q))
    (eq : addr w (crop q)+j = addr (sub w d) (crop (sub q d)))
    (lost : ¬ pick a (sub w d) (crop (sub q d))) :
    pick (diff g (readAt a j)) w (crop q) := by
  apply pDiff.mpr
  refine ⟨p,?_⟩
  unfold pick
  rw [bit_read (addr_pos on),eq]
  exact lost

/-- Universal, not existential, treatment of the two possible child
digits next to a clipped tail. -/
theorem track_ok {m : ℕ} {w q d : Pt} (on : Pairs w (crop q)) (bd : Box 1 d)
    (success : ¬pick (track d m) w (crop q)) :
    pick m (sub w d) (crop (sub q d)) := by
  have x := follow (x:=q.1) (t:=d.1) ⟨bd.1,bd.2.1⟩
  have y := follow (x:=q.2) (t:=d.2) bd.2.2
  have ax := okX_at (t:=d.1) on ⟨bd.1,bd.2.1⟩
  have ay := okY_at (t:=d.2) on bd.2.2
  by_contra bad
  apply success
  simp only [track,pOr]
  have full := (all_ok (pad_of on)).mpr on
  rcases x with ⟨ax0,ex⟩|⟨nx,vx,ex⟩ <;> rcases y with ⟨ay0,ey⟩|⟨ny,vy,ey⟩
  · left;left;left
    exact miss on (pAnd.mpr ⟨ax.mpr ax0,ay.mpr ay0⟩)
      (by simp only [addr,lane,crop];omega) bad
  · left;right;rw [if_neg ny]
    exact miss on (pAnd.mpr ⟨ax.mpr ax0,pDiff.mpr ⟨full,fun e=>vy ((y_ok on).mp e)⟩⟩)
      (by simp only [addr,lane,crop];omega) bad
  · left;left;right;rw [if_neg nx]
    exact miss on (pAnd.mpr ⟨pDiff.mpr ⟨full,fun e=>vx ((x_ok on).mp e)⟩,ay.mpr ay0⟩)
      (by simp only [addr,lane,crop];omega) bad
  · right;rw [if_neg (not_or.mpr ⟨nx,ny⟩)]
    exact miss on (pDiff.mpr ⟨full,fun e=>(pOr.mp e).elim
      (fun x=>vx ((x_ok on).mp x)) (fun y=>vy ((y_ok on).mp y))⟩)
      (by simp only [addr,lane,crop];omega) bad

theorem respond_ok {w q d : Pt} {e : Pt → Bool} {m : ℕ} {t : Pt → ℕ}
    (on : Pairs w (crop q)) (ok : pick (respond e m t) w (crop q))
    (dir : d∈dirs) (enabled : e d=true) (reply : pick (replies d) w (crop q)) :
    pick (t d) (sub w d) (crop (sub q d)) := by
  apply track_ok on (dir_box dir)
  intro bad
  apply (pDiff.mp ok).2
  apply bit_gather.mpr
  exact ⟨d,dir,by rw [if_pos enabled]; exact pAnd.mpr ⟨reply,bad⟩⟩
#print axioms track_ok
#print axioms respond_ok
end KQKLab.Push
