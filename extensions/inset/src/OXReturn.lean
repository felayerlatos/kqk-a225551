import OXTail
import FXData
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch KQKLab.Crest
namespace KQKLab.Inner

/-! The last two infinite branches are proved symbolically. After the
north-west step the first row can rejoin the old strategy immediately.
The second may need one more eastward king step before returning. -/
set_option maxHeartbeats 620000
set_option maxRecDepth 6000

def direct (h : ℤ) (Y u P : Pt) : Bool :=
  payNow sheets h Y u P ||
    (decide (6<h) && (region 4).any fun e =>
       small (h-4) e && sees (sheets (tint h)) false (snap 5 u) P (sub Y e))

theorem direct_ok {h : ℤ} {Y u p P : Pt} (lo : 3≤h) (f : Far u O)
    (ne : u≠p) (a : LikeQ p P) (hit : direct h Y u P = true) :
    Escape (defend sheets) h Y u p := by
  simp only [direct,Bool.or_eq_true] at hit
  rcases hit with done|extra
  · exact paid lo f ne a done
  have gt := of_decide_eq_true (Bool.and_eq_true_iff.mp extra).1
  obtain ⟨e,_,pair⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp extra).2
  obtain ⟨smallE,ok⟩ := Bool.and_eq_true_iff.mp pair
  have b := small_ok.mp smallE
  exact openHigh a (by omega) (by simpa [Box,sub] using b) ok

def dodge (h : ℤ) (X Q : Pt) : Bool :=
  !ray Q (2,0) && KQKLab.Crest.walks sheets h X (-1,-2) Q []

private theorem dodge_ok {h : ℤ} {X q Q : Pt}
    (id : (h=3 ∧ X=(1,2)) ∨ (h=5 ∧ X=(3,4)))
    (eq : LikeQ q Q) (rayEq : DefenseLine q (2,0) ↔ DefenseLine Q (2,0))
    (a : dodge h X Q=true) : defend sheets h X (-1,-2) q := by
  simp only [dodge,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,ray_ok] at a
  have f : flies sheets h X (-1,-2) (fun p=>p==(2,0))=true := by
    rcases id with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  refine shortPath (by omega) (by omega) ?_ eq a.2 f ?_ ?_
  · rcases id with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Box]
  · simp
  intro p P line _ like bad
  have e := same_mark like (beq_iff_eq.mp bad) (by simp [Box])
  subst p;exact (a.1 (rayEq.mp line)).elim

abbrev NW : Pt := (-1,1)
abbrev East : Pt := (1,0)
def turnFour (P : Pt) : Bool :=
  !ray (sub P NW) East &&
    KQKLab.Crest.walks sheets 4 (1,3) (-1,-3) (sub P NW) [(0,-2)] &&
    dodge 5 (3,4) (sub P (0,1))

private theorem turnFour_ok {p P : Pt} (a : Twin p P) (hit : turnFour P=true) :
    defend sheets 4 (1,3) (-1,-3) (sub p NW) := by
  obtain ⟨m,v⟩ := a NW (by simp [Box])
  obtain ⟨r,s⟩ := a (0,1) (by simp [Box])
  simp only [turnFour,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,ray_ok] at hit
  have t := dodge_ok (h:=5) (X:=(3,4)) (.inr ⟨rfl,rfl⟩) r (s (2,0) (by simp [Box])) hit.2
  refine shortPath (bad:=fun _=>false) (by decide) (by decide) (by simp [Box]) m
    hit.1.2 (by decide +kernel) ?_ ?_
  · intro u mem;simp at mem;subst u
    refine ⟨East,by simp [KAdj,East,abs_le],by simp [Far],.inr ⟨?_,?_⟩⟩
    · exact fun line => hit.1.1 ((v East (by simp [Box])).mp line)
    rw [show sub (sub p NW) East = sub p (0,1) by simp only [Prod.ext_iff];omega]
    exact t
  · simp

def extra (h : ℤ) (Y u P : Pt) : Bool :=
  !ray P NW &&
    (if h=2 ∧ Y=(2,1) ∧ u=(-2,-1) then dodge 3 (1,2) (sub P NW)
     else if h=3 ∧ Y=(2,2) ∧ u=(-2,-2) then turnFour P else false)

theorem extra_ok {h : ℤ} {Y u p P : Pt} (a : Twin p P)
    (hit : extra h Y u P = true) : Escape (defend sheets) (h+1) Y u p := by
  obtain ⟨m,v⟩ := a NW (by simp [Box])
  simp only [extra,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,ray_ok] at hit
  have good : ¬DefenseLine p NW := fun line =>
    hit.1 (((twin_zero a).2 NW (by simp [Box])).mp line)
  have choice := hit.2
  split at choice
  · rename_i hxy
    obtain ⟨rfl,rfl,rfl⟩ := hxy
    exact ⟨NW,by simp [KAdj,NW,abs_le],by simp [Far],.inr
      ⟨good,dodge_ok (.inl ⟨rfl,rfl⟩) m (v (2,0) (by simp [Box])) choice⟩⟩
  split at choice
  · rename_i hxy
    obtain ⟨rfl,rfl,rfl⟩ := hxy
    exact ⟨NW,by simp [KAdj,NW,abs_le],by simp [Far],.inr ⟨good,turnFour_ok a choice⟩⟩
  contradiction

def settles (h : ℤ) (Y u P : Pt) := direct (h+1) Y u P || extra h Y u P

theorem settles_ok {h : ℤ} {Y u p P : Pt} (hi : 2≤h) (f : Far u O)
    (ne : u≠p) (a : Twin p P) (hit : settles h Y u P = true) :
    Escape (defend sheets) (h+1) Y u p := by
  simp only [settles,Bool.or_eq_true] at hit
  rcases hit with x|x
  · exact direct_ok (by omega) f ne (twin_zero a).1 x
  exact extra_ok a x

#print axioms settles_ok
end KQKLab.Inner
