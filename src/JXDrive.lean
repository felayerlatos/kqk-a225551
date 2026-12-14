import JXFlight
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem axis_gate : axes = true := by decide +kernel

theorem not_taken {m : ℕ} {w q b : Pt} (a : Box 6 (sub w b))
    (hit : LocalBit (previous m) w q b) : q≠b := by
  have pd:=pad_of (show Pairs (sub w b) (crop (sub q b)) from ⟨a,crop_in _⟩)
  obtain ⟨_,_,_,ne,_⟩ := (post_ok pd).mp (pDiff.mp (pAnd.mp hit).1).1
  intro h;apply ne;rw [h,sub_self,shrink (by simp [Box])]

theorem offer_safe (f : Face) (c : ℤ) {w q b : Pt} (a : Box 6 (sub w b))
    (hit : LocalBit (offer f c) w q b) : q≠b := by
  unfold LocalBit offer at hit
  split at hit
  · exact (bit_empty hit).elim
  have spec := confirmed (f:=f) (c:=min 6 c) axis_gate (by omega) (by omega)
  exact not_taken a (included spec.1 hit)

/-- Commit to a single side. The clock drops by one even if Black
moves away from the selected edge: the offer index then drops by three. -/
theorem drive {n k : ℕ} (hn : 18≤n) (f : Face) {b : Pt} (room : KCentral.depth n 5 b)
    {c : ℤ} (budget : 2*dist n b f + c ≤ k) :
    Sound n k b (offer f c) := by
  induction k generalizing b c with
  | zero =>
    have ge := atLeast room f
    rw [offer,if_pos (by omega)];exact sound_empty
  | succ k ih =>
    intro w q box hit
    refine ⟨offer_safe f c box hit,?_⟩
    intro st
    unfold LocalBit offer at hit
    split at hit
    · exact (bit_empty hit).elim
    have spec := confirmed (f:=f) (c:=min 6 c) axis_gate (by omega) (by omega)
    by_cases inside : KCentral.depth n 6 b
    · have step : Sound n (k+1) b (previous (inOpen (shiftOffer f (min 6 c)))) := by
        apply open_sound hn room
        intro v _ adj
        have r : KCentral.depth n 5 v := by
          simp only [KCentral.depth,KAdj,abs_le,Nat.cast_ofNat] at inside adj ⊢;omega
        apply ih r
        have := local_price b v n f (min 6 c)
        omega
      exact (step w q box (included spec.1 hit)).2 st
    · have cap := charge_cap hn st.2.2.1 f
      have bound := spec.2 _ (five hn room inside)
      exact shelf_win hn (by omega : 2*capDist (wall n b) f+min 6 c ≤ ((k+1:ℕ):ℤ))
        st box (included bound hit)

#print axioms axis_gate
#print axioms offer_safe
#print axioms drive
end KQKLab.Push
