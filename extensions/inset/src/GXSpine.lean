import GXFee
import PXSpine

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest
set_option maxHeartbeats 1200000

/-- As in PXSpine, retain the parity of the shortest witness. The lower
diagonal now has sum -2, so a clipped 9 requires the opposite endpoint -11. -/
def ladder : List Pt := (cols 11).flatMap fun x => [(x,-2-x),(x,-1-x)]

def firstTest (z : ℕ) (c : ℤ) (V T : Pt) : Prop :=
  c=(1-(z:ℤ))%2 ∧ T.1 ≤ 1-(z:ℤ) ∧ T.2 ≤ 1-(z:ℤ) ∧
  (z=1 → V=(0,2) → c=1)

instance (z : ℕ) (c : ℤ) (V T : Pt) : Decidable (firstTest z c V T) := by
  unfold firstTest; infer_instance

def spineTest (M : Pack) (z : ℕ) (c : ℤ) (V P T : Pt) : Bool :=
  let w := snap 5 (sub T V)
  if !wide w O || skip w P || capture w P then true else
    sees (M (tint (c+z+2))) false w P (inset z c V T) &&
    (if firstTest z c V T then sees (M .odd) true w P (plus T V) else true)

def thread (M : Pack) (z : ℕ) (c : ℤ) (V P : Pt) : Bool :=
  if !fee z c V P || ray P O then true else ladder.all (spineTest M z c V P)

def survey (M : Pack) (z : ℕ) (c : ℤ) : Bool :=
  (region 3).all fun V => queens.all (thread M z c V)

def Surveyed (M : Pack) : Prop :=
  ∀ z : ℕ, z ≤ 2 → ∀ c : ℤ, 0 ≤ c → c ≤ 1 → survey M z c = true

theorem ladder_mem {U : Pt} (lo : -2 ≤ sm U) (hi : sm U ≤ -1)
    (x : U.1 ≤ 9) (y : U.2 ≤ 9) : U ∈ ladder := by
  unfold sm at lo hi
  refine List.mem_flatMap.mpr ⟨U.1,cols_ok.mpr (by omega),?_⟩
  simp [Prod.ext_iff]; omega


private theorem slide {z : ℕ} {a : ℤ} {U V T : Pt}
    (low : 2-(z:ℤ) ≤ leastA z (a%2) T)
    (bd : Box (a - leastA z (a%2) T) (sub U T)) :
    Box (a+z-2) (sub (plus U V) (inset z (a%2) V T)) := by
  unfold inset
  generalize leastA z (a%2) T = r at *
  simp [Box,snap,trim] at bd ⊢
  omega

theorem compressSheet {z : ℕ} {a : ℤ} {U V : Pt} (hz : z ≤ 2)
    (big : 2 ≤ a+z) (x : U.1 ≤ a) (y : U.2 ≤ a)
    (lo : -2 ≤ sm U) (hi : sm U ≤ -1) (v : Box 3 V) :
    ∃ T ∈ ladder, snap 5 (sub T V) = snap 5 (sub U V) ∧
      Box (a+z-2) (sub (plus U V) (inset z (a%2) V T)) := by
  let t := 8+a%2
  have h : 8 ≤ t ∧ t ≤ 9 ∧ a%2=t-8 := by unfold t;omega
  by_cases one : t < U.1
  · let T : Pt := (t,sm U-t)
    have st : sm T=sm U := by simp [sm,T]
    unfold sm at lo hi
    have e : leastA z (a%2) T=t := by simp [leastA,T,sm];omega
    refine ⟨T,ladder_mem (by rw [st];exact lo) (by rw [st];exact hi)
      (by simp [T];omega) (by simp [T,sm];omega),?_,slide ?_ ?_⟩
    · simp [T,sm,snap,trim,Box,Prod.ext_iff] at v ⊢;omega
    · rw [e];omega
    · rw [e];simp [Box,T,sm];omega
  by_cases two : t < U.2
  · let T : Pt := (sm U-t,t)
    have st : sm T=sm U := by simp [sm,T]
    unfold sm at lo hi
    have e : leastA z (a%2) T=t := by simp [leastA,T,sm];omega
    refine ⟨T,ladder_mem (by rw [st];exact lo) (by rw [st];exact hi)
      (by simp [T,sm];omega) (by simp [T];omega),?_,slide ?_ ?_⟩
    · simp [T,sm,snap,trim,Box,Prod.ext_iff] at v ⊢;omega
    · rw [e];omega
    · rw [e];simp [Box,T,sm];omega
  obtain ⟨l,r⟩ := minimal x y big
  refine ⟨U,ladder_mem lo hi (by omega) (by omega),rfl,slide l ?_⟩
  simp [Box];omega

#print axioms compressSheet
end KQKLab.Crest


