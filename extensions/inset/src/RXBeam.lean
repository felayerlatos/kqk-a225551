import PXMask
import MWFold

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt)
open KQKLab.Local KQKLab.Tile
namespace KQKLab.Beam
set_option maxHeartbeats 1000000

/-- A distant representative stores only its lines through the unit square.
Each retained line must have a possible intersection outside Box 4. -/
private def mag (x : ℤ) := max x (-x)

def reaches (q P : Pt) : Bool :=
  if small 4 P then ray q P else
  let a := q.1
  let b := q.2
  let x := P.1
  let y := P.2
  let s := x+y
  let t := x-y
  (decide (1 < mag (x)) || a == x || decide (4 < mag (b) + mag (x-a))) &&
  (decide (1 < mag (y)) || b == y || decide (4 < mag (a) + mag (y-b))) &&
  (decide (2 < mag (s)) || a+b == s || decide (4 < mag (s-a)) || decide (4 < mag (s-b))) &&
  (decide (2 < mag (t)) || a-b == t || decide (4 < mag (t-a)) || decide (4 < mag (t+b)))

private theorem remote {p P q : Pt} (far : ¬Box 4 p) (rep : ¬Box 4 P)
    (hx : -1 ≤ P.1 → P.1 ≤ 1 → P.1 = p.1)
    (hy : -1 ≤ P.2 → P.2 ≤ 1 → P.2 = p.2)
    (hs : -2 ≤ P.1+P.2 → P.1+P.2 ≤ 2 → P.1+P.2 = p.1+p.2)
    (ht : -2 ≤ P.1-P.2 → P.1-P.2 ≤ 2 → P.1-P.2 = p.1-p.2)
    (b : Box 3 q) (line : DefenseLine q p) : reaches q P = true := by
  unfold Box at far b
  unfold DefenseLine at line
  simp only [reaches,away rep,Bool.false_eq_true,if_false,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · unfold mag; omega
  · unfold mag; omega
  · unfold mag; omega
  · unfold mag; omega

-- Same representatives as MWFold.queen_rep, retaining the narrow projections.
local macro "remoteQ" : tactic =>
  `(tactic| (refine ⟨.inr ⟨?_,?_⟩,?_,?_,?_⟩
             · unfold Box; omega
             · simp [Box]
             · intro b hb
               simp [DefenseLine,Box] at hb ⊢
               omega
             · simp <;> omega
             · simp <;> omega))


local macro "beam" h:ident : tactic =>
  `(tactic| (intro q b line
             refine remote $h ?_ ?_ ?_ ?_ ?_ b line <;> simp [Box] <;> omega))

theorem beam_rep {p : Pt} (e : p ≠ O) :
    ∃ P ∈ queens, LikeQ p P ∧ ∀ q : Pt, Box 3 q → DefenseLine q p → reaches q P = true := by
  by_cases near : Box 4 p
  · refine ⟨p,queen_near e near,⟨.inl rfl,fun _ _ => Iff.rfl,Iff.rfl,Iff.rfl⟩,?_⟩
    intro q _ line
    simp [reaches,small_ok.mpr near,ray_ok.mpr line]
  unfold Box at near
  by_cases h0 : -1 ≤ p.1 ∧ p.1 ≤ 1
  · refine ⟨(p.1,5),?_,?_,?_⟩
    · simp [queens]; omega
    · remoteQ
    · beam near
  by_cases h1 : -1 ≤ p.2 ∧ p.2 ≤ 1
  · refine ⟨(5,p.2),?_,?_,?_⟩
    · simp [queens]; omega
    · remoteQ
    · beam near
  by_cases h2 : -2 ≤ p.1+p.2 ∧ p.1+p.2 ≤ 2
  · refine ⟨(5,p.1+p.2-5),?_,?_,?_⟩
    · simp [queens]; omega
    · remoteQ
    · beam near
  by_cases h3 : -2 ≤ p.1-p.2 ∧ p.1-p.2 ≤ 2
  · refine ⟨(5,5-(p.1-p.2)),?_,?_,?_⟩
    · simp [queens]; omega
    · remoteQ
    · beam near
  exact ⟨(5,2),by decide,by remoteQ,by beam near⟩


#print axioms beam_rep
end KQKLab.Beam
