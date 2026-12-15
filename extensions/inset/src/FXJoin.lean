import FXMask
import FXSqueeze
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest

set_option maxHeartbeats 1000000

private theorem brace {u p Y : Pt} (h : Rib u p Y) (turn : Bool) :
    lit (strut u p turn) (if turn then flip Y else Y) := by
  have pick (v : Pt) (mem : v ∈ [(2,-2),(2,-1),(2,0),(2,1)]) (t : tip u p v.2=true) :
      lit (strut u p turn) (if turn then flip v else v) := by
    unfold strut
    apply hit_or.mpr
    right
    apply hit_total.mpr
    exact ⟨v,mem,bit_if t⟩
  rcases h with ⟨lo,hi,⟨e,h⟩|⟨e,h⟩⟩|⟨rfl,h⟩
  · apply pick
    · simp [Prod.ext_iff];omega
    · simp only [tip,if_neg (show Y.2 ≠ -2 by omega),h]
  · have cases : Y=(-2,-1) ∨ Y=(-2,0) ∨ Y=(-2,1) := by simp [Prod.ext_iff];omega
    apply hit_or.mpr;left
    rw [if_pos h]
    simp only [hit_or]
    rcases cases with rfl|rfl|rfl
    · exact .inl (.inl (hit_mark _))
    · exact .inl (.inr (hit_mark _))
    · exact .inr (hit_mark _)
  · exact pick _ (by simp) h

private theorem atGate {u p T : Pt} (offP : ¬DefenseLine p O)
    (req : Demand u p T) : lit (landing u p) T := by
  simp only [landing,off offP,Bool.false_eq_true,if_false,hit_or]
  rcases req with h|h|h
  · exact .inl (.inl (center h))
  · exact .inl (.inr (brace h false))
  · exact .inr (brace h true)

private theorem trimOk {u p P : Pt} (hp : LikeQ p P) (ne : u ≠ p) :
    skip (snap 5 u) P = false := by
  by_contra bad
  have eq : Box 4 (snap 5 u) ∧ snap 5 u=P := by simpa [skip] using bad
  exact ne ((same_near (snap_match u) eq.1).trans
    (eq.2.trans (same_near hp.1 (eq.2 ▸ eq.1)).symm))

theorem lookup {m : Pack} (ok : Grid m) {u p P : Pt}
    (mem : P ∈ queens) (hp : LikeQ p P) (far : Far u O) (ne : u ≠ p) :
    (KAdj O p ∧ Far u p) ∨
    (let v := snap 5 u
     let e := offer (m .even false) false v P
     let o := offer (m .odd false) false v P
     let t := offer (m .two false) false v P
     let f := offer (m .one false) false v P
     covers (enlarge o) (Ridge.requireCell (m .even) false v P) = true ∧
     covers (enlarge e &&& enlarge t) (Ridge.requireCell (m .odd) false v P) = true ∧
     covers (enlarge f) (Ridge.requireCell (m .two) false v P) = true ∧
     covers e (Ridge.requireCell (m .odd) true v P) = true ∧
     covers (e &&& o &&& t &&& f) (landing v P) = true) := by
  by_cases eat : capture (snap 5 u) P = true
  · have good : KAdj O P ∧ Far (snap 5 u) P := by simpa [capture] using eat
    have hd := adj_box good.1
    have same := same_near hp.1 (by unfold Box at hd ⊢;omega)
    exact .inl (same.symm ▸ (show KAdj O P ∧ Far u P from ⟨good.1,match_far (snap_match u) hd good.2⟩))
  have f : Far (snap 5 u) O := by simp [snap,trim,Far] at far ⊢;omega
  have row := ok _ (snap_box u) f P mem
  simp only [inspect,trimOk hp ne,Bool.false_or,eat,Bool.false_eq_true,if_false,Bool.and_eq_true] at row
  exact .inr ⟨row.1.1.1.1,row.1.1.1.2,row.1.1.2,row.1.2,row.2⟩

theorem late {m : Pack} (ok : Grid m) (j : Stage)
    {a : ℤ} {z : ℕ} {U V p : Pt} (hz : 3 ≤ z) (ha : -1 ≤ a)
    (x : U.1 ≤ a) (y : U.2 ≤ a) (lo : -2 ≤ sm U) (hi : sm U ≤ -1)
    (far : Far (sub U V) O) (clear : ¬DefenseLine p O) (ne : sub U V ≠ p)
    (reg : Clean z V p) :
    Escape (Ridge.Active (m j)) (a+z+2) (plus U V) (sub U V) p := by
  have nz : p ≠ O := fun e => clear (by rw [e];exact .inl rfl)
  obtain ⟨P,mem,hp⟩ := queen_rep nz
  rcases lookup ok mem hp far ne with ⟨adj,f⟩|⟨_,_,_,_,win⟩
  · exact ⟨p,adj,f,.inl rfl⟩
  let Y := Ridge.shrink (a+z-2) (plus U V)
  have req := squeeze hz ha x y lo hi reg hp
  have pay := hit_cover win (atGate (match_off hp clear) req)
  have ans : lit (offer (m j false) false (snap 5 (sub U V)) P) Y := by
    simp only [hit_and] at pay
    cases j
    · exact pay.1.1.1
    · exact pay.1.1.2
    · exact pay.1.2
    · exact pay.2
  have bound : Box 5 Y := by
    change Demand _ _ Y at req
    simp [Demand,Rib,Box,Prod.ext_iff] at req
    unfold Box;omega
  apply Ridge.grantHigh (offer_zero (m:=m j) (low:=false) hp bound ans) (by omega)
  simp [Y,Ridge.shrink,Box,snap,trim];omega

#print axioms late
end KQKLab.Crest
