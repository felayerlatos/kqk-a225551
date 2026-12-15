import PXMask
import PXRemote

/-! A first crossing has sum zero or minus one. Above a fixed cutoff, saturate
the larger coordinate without changing the clipped king or the parity.
All further height can be spent on a translation of the base sheet. -/
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile
namespace KQKLab.Launch

set_option maxHeartbeats 1200000

def spine : List Pt :=
  (cols 10).flatMap (fun x => [(x,-x),(x,-1-x)])

def leastA (z : ℕ) (c : ℤ) (U : Pt) : ℤ :=
  let t := max (2-(z:ℤ)) (max U.1 U.2)
  t + (c-t)%2

def inset (z : ℕ) (c : ℤ) (V U : Pt) : Pt :=
  let y := plus U V
  sub y (snap (leastA z c U + z - 2) y)

def sees (m : Deck) (low : Bool) (u p Y : Pt) : Bool :=
  small 5 Y && (offer (m low) low u p).testBit (slot Y)

def spineRow (m : Deck) (z : ℕ) (c : ℤ) (V P U : Pt) : Bool :=
  let w := snap 5 (sub U V)
  if !wide w O || skip w P then true else
    sees m false w P (inset z c V U) &&
    (if c+z=1 ∧ U.1≤c ∧ U.2≤c then sees m true w P (plus U V) else true)

def strand (m : Deck) (z : ℕ) (c : ℤ) (V P : Pt) : Bool :=
  if !ticket z c V P || ray P O then true else spine.all (spineRow m z c V P)

def atlas (m : Deck) (z : ℕ) (c : ℤ) : Bool :=
  (region 3).all fun V => !berth z c V || queens.all (strand m z c V)

def Traversed (m : Deck) : Prop :=
  ∀ z : ℕ, z ≤ 2 → ∀ c : ℤ, 0 ≤ c → c ≤ 1 → atlas m z c = true

theorem spine_mem {U : Pt} (lo : -1 ≤ sm U) (hi : sm U ≤ 0)
    (x : U.1 ≤ 9) (y : U.2 ≤ 9) : U ∈ spine := by
  unfold sm at lo hi
  refine List.mem_flatMap.mpr ⟨U.1,cols_ok.mpr (by omega),?_⟩
  simp [Prod.ext_iff]; omega

theorem minimal {z : ℕ} {a : ℤ} {U : Pt} (x : U.1 ≤ a) (y : U.2 ≤ a)
    (big : 2 ≤ a + z) :
    2-(z:ℤ) ≤ leastA z (a%2) U ∧ leastA z (a%2) U ≤ a := by
  simp only [leastA];omega

private theorem slide {z : ℕ} {a : ℤ} {U V T : Pt}
    (low : 2-(z:ℤ) ≤ leastA z (a%2) T)
    (bd : Box (a - leastA z (a%2) T) (sub U T)) :
    Box (a+z-2) (sub (plus U V) (inset z (a%2) V T)) := by
  unfold inset
  generalize leastA z (a%2) T = r at *
  simp [Box,snap,trim] at bd ⊢
  omega

theorem compress_high {z : ℕ} {a : ℤ} {U V : Pt} (hz : z ≤ 2)
    (big : 2 ≤ a+z) (x : U.1 ≤ a) (y : U.2 ≤ a)
    (lo : -1 ≤ sm U) (hi : sm U ≤ 0) (v : Box 3 V) :
    ∃ T ∈ spine, snap 5 (sub T V) = snap 5 (sub U V) ∧
      Box (a+z-2) (sub (plus U V) (inset z (a%2) V T)) := by
  let t := 8+a%2
  have h : 8 ≤ t ∧ t ≤ 9 ∧ a%2=t-8 := by unfold t;omega
  by_cases one : t < U.1
  · let T : Pt := (t,sm U-t)
    have st : sm T=sm U := by simp [sm,T]
    unfold sm at lo hi
    have e : leastA z (a%2) T=t := by simp [leastA,T,sm];omega
    refine ⟨T,spine_mem (by rw [st];exact lo) (by rw [st];exact hi)
      (by simp [T];omega) (by simp [T,sm];omega),?_,slide ?_ ?_⟩
    · simp [T,sm,snap,trim,Box,Prod.ext_iff] at v ⊢;omega
    · rw [e];omega
    · rw [e];simp [Box,T,sm];omega
  by_cases two : t < U.2
  · let T : Pt := (sm U-t,t)
    have st : sm T=sm U := by simp [sm,T]
    unfold sm at lo hi
    have e : leastA z (a%2) T=t := by simp [leastA,T,sm];omega
    refine ⟨T,spine_mem (by rw [st];exact lo) (by rw [st];exact hi)
      (by simp [T,sm];omega) (by simp [T];omega),?_,slide ?_ ?_⟩
    · simp [T,sm,snap,trim,Box,Prod.ext_iff] at v ⊢;omega
    · rw [e];omega
    · rw [e];simp [Box,T,sm];omega
  obtain ⟨l,r⟩ := minimal x y big
  refine ⟨U,spine_mem lo hi (by omega) (by omega),rfl,slide l ?_⟩
  simp [Box];omega

#print axioms compress_high
end KQKLab.Launch
