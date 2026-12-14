import MWBits
import MWFold
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
namespace KQKLab.Tile
set_option maxHeartbeats 600000

theorem same_near {x y : Pt} (a : Match4 x y) (small : Box 4 y) : x=y := by
  rcases a with e|⟨_,h⟩
  · exact e
  exact (h small).elim
theorem near_same {x y : Pt} (a : Match4 x y) (small : Box 4 x) : x=y := by
  rcases a with e|⟨h,_⟩
  · exact e
  exact (h small).elim

theorem match_step {x y d : Pt} (a : Match4 x y) (s : Box 1 d) :
    code (sub x d) = code (sub y d) := by
  rcases a with e|⟨m,n⟩
  · rw [e]
  have f : ¬Box 3 (sub x d) := by simp [Box] at m s ⊢;omega
  have g : ¬Box 3 (sub y d) := by simp [Box] at n s ⊢;omega
  simp [code,away f,away g]

theorem match_code {x y : Pt} (a : Match4 x y) : code x = code y := by
  simpa [sub] using match_step a (d:=O) (by simp [Box])

theorem match_far {x y d : Pt} (a : Match4 x y) (s : Box 1 d) (f : Far y d) :
    Far x d := by
  rcases a with e|⟨m,_⟩
  · exact e.symm ▸ f
  unfold Far;unfold Box at m s;omega

theorem match_off {p P : Pt} (a : LikeQ p P) (n : ¬DefenseLine p O) : ¬DefenseLine P O :=
  fun e => n ((a.2.1 O (by simp [Box])).mpr e)

/-- The bit chosen after the white action gives one actual legal black displacement.
The outward shift e belongs to the successor, not to the king or queen. -/
theorem reply_sound {m : Table} {Y u p U P e : Pt} {r : ℤ}
    (a : Match4 u U) (q : LikeQ p P) (hy : Box 5 Y)
    (he : Box r e) (hr : r ≤ 1)
    (ans : lit (replies m U P) (sub Y e)) : Grant m r Y u p := by
  obtain ⟨d,mem,used⟩ := hit_total.mp ans
  have adj := from_dirs mem
  have hd := adj_box adj
  by_cases choose : (wide U d && !ray P d) = true
  · have ok : Far U d ∧ ¬DefenseLine P d := by
      simpa only [Bool.and_eq_true, wide_ok, Bool.not_eq_true',← Bool.not_eq_true,ray_ok] using choose
    have offP : ¬DefenseLine p d := fun e' => ok.2 ((q.2.1 d hd).mp e')
    refine ⟨d,adj,match_far a hd ok.1,.inr ⟨offP,e,he,?_⟩⟩
    rw [if_pos choose] at used
    have b : Box 6 (sub Y e) := by simp [Box] at hy he ⊢;omega
    have c : Box 1 (opp d) := by simp [Box] at hd ⊢;omega
    have v := (hit_push b c).mp used
    have eq : sub (sub Y e) (opp d) = sub (plus Y d) e := by
      simp [Prod.ext_iff,opp];omega
    rw [eq] at v
    have near : Box 7 (sub (plus Y d) e) := by simp [Box] at hy hd he ⊢;omega
    constructor
    · exact in_rect near (hit_and.mp v).2
    · unfold tile
      rw [match_step a hd,match_step q.1 hd]
      exact v
  · rw [if_neg choose] at used
    exact (hit_zero used).elim

def Ticket (m : Table) (r : ℤ) (Y U P : Pt) : Prop :=
  (r=0 ∧ lit (ports U P ||| seedMoves U P) Y) ∨
  (r=1 ∧ lit (slides m U P ||| walks m U P) Y)

theorem grant_row {m : Table} {Y u p : Pt} {r : ℤ}
    (done : Closed m) (far : Far u O) (np : p≠O) (ne : u≠p)
    (hy : Box 5 Y)
    (get : ∀ U P, Match4 u U → LikeQ p P → Ticket m r Y U P) :
    Grant m r Y u p := by
  obtain ⟨U,memU,a⟩ := king_rep far
  obtain ⟨P,memP,q⟩ := queen_rep np
  have ns : skip U P = false := by
    by_contra h
    have eq : Box 4 U ∧ U=P := by simpa [skip] using h
    exact ne ((same_near a eq.1).trans (eq.2.trans (same_near q.1 (eq.2 ▸ eq.1)).symm))
  by_cases eat : capture U P = true
  · have ok : KAdj O P ∧ Far U P := by simpa [capture] using eat
    have hd := adj_box ok.1
    have same := same_near q.1 (by unfold Box at hd ⊢;omega)
    exact ⟨P,ok.1,match_far a hd ok.2,.inl same.symm⟩
  have row := done U memU P memP
  simp only [verifyRow,ns,Bool.false_or,eat,Bool.false_eq_true,if_false,Bool.and_eq_true] at row
  rcases get U P a q with ⟨rfl,t⟩|⟨rfl,t⟩
  · apply reply_sound (m:=m) (e:=O) a q hy (by simp [Box]) (by decide)
    simpa [sub] using hit_cover row.1 t
  obtain ⟨e,he,litE⟩ := hit_grow hy (hit_cover row.2 t)
  exact reply_sound a q hy he (by decide) litE

#print axioms grant_row
end KQKLab.Tile
