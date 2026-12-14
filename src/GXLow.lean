import GXHooks
import GXSeat
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev diagonal : Pt := (-1,-1)

/-- These five replies suffice when the king reaches the first diagonal
after a single queen move, except for the narrow rank. -/
def smallSeats : List Pt := [(0,1),(1,0),(1,1),(1,2),(2,1)]

def opening (v p : Pt) : Bool :=
  (v == (0,1) && p != (2,-1)) || (v == (1,0) && p != (-1,2)) ||
  (v == (1,1) && (small 4 p || (p.1 != -1 && p.2 != -1))) ||
  (v == (1,2) && p == (-1,-3)) || (v == (2,1) && p == (-3,-1))

def hands (v : Pt) : Bool :=
  let X := plus diagonal v
  let w := sub diagonal v
  flies sheets 2 X w (fun _ => false) &&
    queens.all fun p => ray p O || !opening v p || walks sheets 2 X w p []

private theorem tableOK : smallSeats.all hands = true := by decide +kernel

private theorem point_eq {p P : Pt} (r : LikeQ p P) (v : Pt) (b : Box 4 v) :
    (p = v ↔ P = v) := by
  rcases r.1 with rfl|⟨s,t⟩
  · rfl
  constructor <;> rintro rfl <;> contradiction

private theorem opening_rep {v p P : Pt} (r : LikeQ p P) :
    opening v p = opening v P := by
  have a := neg_mark r
  have b : Box 4 p ↔ Box 4 P := by
    rcases r.1 with rfl|⟨s,t⟩
    · rfl
    simp only [s,t]
  apply Bool.eq_iff_iff.mpr
  simp only [opening,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,small_ok]
  simp only [ne_eq,a.1,a.2,b,point_eq r (2,-1) (by simp [Box]),
    point_eq r (-1,2) (by simp [Box]),point_eq r (-1,-3) (by simp [Box]),
    point_eq r (-3,-1) (by simp [Box])]

def readySeat (v Q : Pt) : Prop :=
  ¬DefenseLine Q v ∧ opening v (sub Q v) = true

theorem openingPass {v V Q : Pt} (step : KAdj V v) (ok : readySeat v Q) :
    Escape (defend sheets) 2 (plus diagonal V) (sub diagonal V) (sub Q V) := by
  obtain ⟨safe,fee⟩ := ok
  have mem : v ∈ smallSeats := by
    simp only [smallSeats,List.mem_cons,List.not_mem_nil,or_false]
    simp only [opening,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at fee
    tauto
  have far : Far diagonal v := by
    simp [smallSeats,Prod.ext_iff] at mem
    simp [Far];omega
  have b : Box 8 (sub (plus diagonal v) (sub diagonal v)) := by
    simp [smallSeats,Prod.ext_iff] at mem
    simp [Box];omega
  apply atSeat step far safe
  have free : ¬DefenseLine (sub Q v) O := by simp [DefenseLine] at safe ⊢;omega
  have nz : sub Q v ≠ O := fun e => free (by rw [e];left;rfl)
  obtain ⟨P,rep,r⟩ := queen_rep nz
  have done := List.all_eq_true.mp tableOK v mem
  simp only [hands,Bool.and_eq_true] at done
  have walk := List.all_eq_true.mp done.2 P rep
  rw [opening_rep r] at fee
  simp only [off (match_off r free),fee,Bool.not_true,Bool.false_or] at walk
  exact shortPath (by decide) (by decide) b r walk done.1 (by simp) (by simp)

theorem doubleOne {Q : Pt} (band : ¬Box 6 Q ∨ sm Q = -1) (notOne : sm Q ≠ 1) :
    Escape (defend sheets) 2 (plus diagonal (1,1)) (sub diagonal (1,1)) (sub Q (1,1)) := by
  have go : readySeat (0,1) Q ∨ readySeat (1,0) Q ∨ readySeat (1,2) Q ∨ readySeat (2,1) Q := by
    simp [sm,Box] at band notOne
    simp [readySeat,DefenseLine,opening,Prod.ext_iff]
    omega
  rcases go with h|h|h|h
  all_goals exact openingPass (by simp [KAdj,abs_le]) h

theorem normalTwo {V Q : Pt} (band : ¬Box 6 Q ∨ sm Q = -1)
    (safe : ¬DefenseLine Q V) (f : normal 1 V Q = true) :
    Escape (defend sheets) 2 (plus diagonal V) (sub diagonal V) (sub Q V) := by
  have shape : (V = (1,1) ∧ sm Q ≠ 1) ∨
      (V = (1,0) ∧ Q.2 ≠ 1 ∧ Q.1 ≠ 0) ∨ (V = (2,0) ∧ Q.1 ≠ 1) ∨
      (V = (0,1) ∧ Q.1 ≠ 1 ∧ Q.2 ≠ 0) ∨ (V = (0,2) ∧ Q.2 ≠ 1) := by
    simp [normal,firstSide,Prod.ext_iff] at f ⊢;tauto
  rcases shape with ⟨rfl,x⟩|⟨rfl,x,y⟩|⟨rfl,x⟩|⟨rfl,x,y⟩|⟨rfl,x⟩
  · exact doubleOne band x
  · have go : readySeat (0,1) Q ∨ readySeat (1,1) Q := by
      simp [sm,Box,DefenseLine] at band safe
      simp [readySeat,DefenseLine,opening,Prod.ext_iff,Box]
      omega
    rcases go with h|h <;> exact openingPass (by simp [KAdj,abs_le]) h
  · have go : readySeat (1,0) Q ∨ readySeat (1,1) Q := by
      simp [sm,Box,DefenseLine] at band safe
      simp [readySeat,DefenseLine,opening,Prod.ext_iff,Box]
      omega
    rcases go with h|h <;> exact openingPass (by simp [KAdj,abs_le]) h
  · have go : readySeat (1,0) Q ∨ readySeat (1,1) Q := by
      simp [sm,Box,DefenseLine] at band safe
      simp [readySeat,DefenseLine,opening,Prod.ext_iff,Box]
      omega
    rcases go with h|h <;> exact openingPass (by simp [KAdj,abs_le]) h
  · have go : readySeat (0,1) Q ∨ readySeat (1,1) Q := by
      simp [sm,Box,DefenseLine] at band safe
      simp [readySeat,DefenseLine,opening,Prod.ext_iff,Box]
      omega
    rcases go with h|h <;> exact openingPass (by simp [KAdj,abs_le]) h

#print axioms normalTwo
#print axioms doubleOne
end KQKLab.Crest
