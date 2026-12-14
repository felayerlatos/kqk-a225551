import GXTraverse

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest
set_option maxHeartbeats 1200000

private theorem sheetRow {M : Pack} {z : ℕ} {c : ℤ} {V p P U T : Pt}
    (done : Surveyed M) (hz : z≤2) (lc : 0≤c) (rc : c≤1)
    (bd : Box 3 V) (pass : fee z c V P = true) (q : LikeQ p P) (mem : P ∈ queens)
    (far : Far (sub U V) O) (free : ¬DefenseLine p O) (ne : sub U V ≠ p)
    (no : ¬capture (snap 5 (sub U V)) P = true)
    (sp : T ∈ ladder) (eq : snap 5 (sub T V) = snap 5 (sub U V)) :
    sees (M (tint (c+z+2))) false (snap 5 (sub U V)) P (inset z c V T) = true ∧
    (firstTest z c V T → sees (M .odd) true (snap 5 (sub U V)) P (plus T V) = true) := by
  have x := List.all_eq_true.mp (done z hz c lc rc) V (region_ok.mpr bd)
  have y := List.all_eq_true.mp x P mem
  simp only [thread,pass,off (match_off q free),Bool.not_true,Bool.false_or,
    Bool.false_eq_true,if_false] at y
  have a := List.all_eq_true.mp y T sp
  have ns : skip (snap 5 (sub U V)) P = false := by
    by_contra bad
    have same : Box 4 (snap 5 (sub U V)) ∧ snap 5 (sub U V)=P := by simpa [skip] using bad
    exact ne ((same_near (snap_match _) same.1).trans
      (same.2.trans (same_near q.1 (same.2 ▸ same.1)).symm))
  have proj : Far (snap 5 (sub U V)) O := by simp [snap,trim,Far] at far ⊢;omega
  simp only [spineTest,eq,wide_ok.mpr proj,ns,no,Bool.not_true,Bool.false_or,
    Bool.false_eq_true,if_false,Bool.and_eq_true] at a
  exact ⟨a.1,fun h => by simpa only [if_pos h] using a.2⟩

theorem passSurvey {M : Pack} (done : Surveyed M) : PassToSheet M := by
  intro z a U V p P hz high x y lo hi far free ne bd q mem pass extra
  by_cases eat : capture (snap 5 (sub U V)) P = true
  · have hit : KAdj O P ∧ Far (snap 5 (sub U V)) P := by simpa [capture] using eat
    have b := adj_box hit.1
    have eq := same_near q.1 (by unfold Box at b ⊢;omega)
    exact ⟨P,hit.1,match_far (snap_match _) b hit.2,.inl eq.symm⟩
  have row (T : Pt) := sheetRow (T:=T) (c:=a%2) done hz (by omega) (by omega) bd pass q mem far free ne eat
  by_cases short : a+z+2=3
  · have near := ladder_mem lo hi (by omega) (by omega)
    have t : firstTest z (a%2) V U := by
      unfold firstTest
      refine ⟨by omega,by omega,by omega,?_⟩
      intro z1 v
      exact (extra z1 v).resolve_left (by omega)
    rw [short]
    exact openLow q ((row U near rfl).2 t)
  · obtain ⟨T,sp,eq,shift⟩ := compressSheet hz (by omega) x y lo hi bd
    have proof := (row T sp eq).1
    have phase : tint (a%2+z+2) = tint (a+z+2) := by
      unfold tint;split_ifs <;> first | rfl | omega
    rw [phase] at proof
    exact openHigh q (by omega) (by rw [show a+z+2-4=a+z-2 by omega];exact shift) proof

theorem toSheet : PassToSheet Crest.sheets := passSurvey surveyed

#print axioms toSheet
end KQKLab.Crest
