import JXTrack
import JXGeo
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

/-! The masks have to say two different things about Black's freedom.
The universal condition may count extra replies. The witness for non-
stalemate may not. -/
set_option maxHeartbeats 900000

theorem one_six {p : Pt} (a : Box 1 p) : Box 6 p := by simp [Box] at *;omega
theorem five_six {p : Pt} (a : Box 5 p) : Box 6 p := by simp [Box] at *;omega

theorem aim_ok {w q d : Pt} (on : Pairs w q) (bd : Box 1 d) :
    pick (aim d) w q ↔ Axis q d := by
  simp only [Box] at bd
  rw [aim,pOr,areaQ (pad_of on) (by simp [Box];omega) (by simp [Box];omega),
    areaQ (pad_of on) (by simp [Box];omega) (by simp [Box];omega)]
  simp only [Inner,Pairs,Box,Axis] at on ⊢;omega

theorem zone_ok {w q d : Pt} (on : Pairs w q) (bd : Box 1 d) :
    ¬ pick (kingZone d) w q ↔ Far w d := by
  simp only [Box] at bd
  rw [kingZone,areaK (pad_of on) (by simp [Box];omega) (by simp [Box];omega),
    and_iff_right on]
  simp only [Inner,Far];omega

theorem certain_ok {w q d : Pt} (a : pick (certain d) w (crop q))
    (bw : Box 5 w) (bd : Box 1 d) : Far w d ∧ ¬Attacked w q d := by
  have on : Pairs w (crop q) := ⟨five_six bw,crop_in q⟩
  obtain ⟨p,t⟩:=pAnd.mp a
  have ex := (pDiff.mp p).2
  rw [pOr,not_or,zone_ok on bd] at ex
  rw [pOr,home_ok on,thin,pOr,
    areaQ (pad_of on) (by simp [Box]) (by simp [Box]),
    areaQ (pad_of on) (by simp [Box]) (by simp [Box])] at t
  have cut : Box 5 (crop q) ∨ Strip (crop q) := by
    simp only [Inner,Strip] at t ⊢;tauto
  refine ⟨ex.1,?_⟩
  intro attack
  apply ex.2
  rw [facing,pAnd,pOr,home_ok on,aim_ok on bd,vision_ok on (one_six bd)]
  have ray := (strip_attack bw bd cut).mpr attack
  have line := KCentral.ray ray
  refine ⟨?_,ray⟩
  have bq := crop_in q
  simp only [Box,Strip,DefenseLine,Axis] at line bd cut bq ⊢
  omega

theorem reply_ok {w q d : Pt} (bw : Box 5 w) (bd : Box 1 d)
    (post : pick postMask w (crop q)) (sep : Far w d)
    (legal : d=q ∨ ¬Attacked w q d) : pick (replies d) w (crop q) := by
  have on : Pairs w (crop q) := ⟨five_six bw,crop_in q⟩
  rw [replies,pDiff,pOr,not_or,zone_ok on bd]
  refine ⟨post,sep,?_⟩
  rw [facing,pAnd,pOr,home_ok on,aim_ok on bd,vision_ok on (one_six bd)]
  rintro ⟨cut,v⟩
  have trueAttack := (crop_attack bw bd cut).mp v
  rcases legal with rfl|h
  · obtain ⟨t,m,k,pos,e,_⟩ := trueAttack
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Prod.ext_iff] at e <;> omega
  · exact h trueAttack

theorem checked {w q : Pt} (bw : Box 5 w) (ok : pick attackMask w (crop q)) :
    Attacked w q O := by
  have on : Pairs w (crop q) := ⟨five_six bw,crop_in q⟩
  rw [attackMask,pAnd,vision_ok on (by simp [Box]),home_ok on] at ok
  rw [crop_eq ok.2] at ok;exact ok.1

theorem strict_ok {w q : Pt} (bw : Box 5 w) (wide : Far w O)
    (ne : w≠q) (away : q≠O) (safe : ¬Attacked w q O) :
    pick strict w (crop q) := by
  have on : Pairs w (crop q) := ⟨five_six bw,crop_in q⟩
  have bd : Box 1 O := by simp [Box]
  rw [strict,pDiff,post_ok (pad_of on),facing,pAnd,pOr,home_ok on,aim_ok on bd,
      vision_ok on (one_six bd)]
  refine ⟨⟨bw,on.2,fun h=>ne ((crop_near bw).mp h.symm).symm,
     fun h=>away ((crop_near (by simp [Box])).mp h),wide⟩,
     fun h=>safe ((crop_attack bw bd h.1).mp h.2)⟩

theorem hop_ok {m : ℕ} {w q : Pt} (on : Pairs w q)
    (hit : pick (hop 13 196 m) w q) : ∃ u, KAdj w u ∧ pick m u q := by
  obtain ⟨d,dir,h⟩:= bit_gather.mp hit
  rw [bit_read (addr_pos on)] at h
  have eq : addr w q + (196:ℤ)*idx 13 d = addr (go w d 1) q := by
    change addr w q + 196*lane d = _
    simp [addr,go,lane];omega
  simp only [Nat.cast_ofNat,eq] at h
  exact ⟨_,adj_iff.mpr ⟨d,dir,rfl⟩,h⟩

#print axioms reply_ok
#print axioms certain_ok
#print axioms strict_ok
end KQKLab.Push
