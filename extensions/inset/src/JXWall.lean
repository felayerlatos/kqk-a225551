import JXGame
import JXBreath
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

/-! Each coordinate carries its distance to both physical edges, saturated
at eight. Zero carries no information about the exact excess. -/
def ridge (n : ℕ) (x : ℤ) : ℤ := max 0 (x+9-n) - max 0 (8-x)
def wall (n : ℕ) (b : Pt) : Pt := (ridge n b.1,ridge n b.2)
def lo (x : ℤ) := max (-6) (-8-min x 0)
def hi (x : ℤ) := min 6 (8-max x 0)
def first (z : Pt) : Pt := (lo z.1,lo z.2)
def last (z : Pt) : Pt := (hi z.1,hi z.2)
def fieldAt (z : Pt) := together (first z) (last z) (first z) (last z)
def nextTo (z d : Pt) := decide (-8≤z.1+d.1 ∧ z.1+d.1≤8 ∧ -8≤z.2+d.2 ∧ z.2+d.2≤8)
def offCorner (z : Pt) := decide ((-8<z.1 ∧ z.1<8) ∨ (-8<z.2 ∧ z.2<8))
def liveAt (z : Pt) :=
  (postMask &&& fieldAt z) &&&
    (attackMask ||| (if offCorner z then diff all home else 0) |||
      gather (fun d => if nextTo z d then certain d else 0))
def mix (t : Pt → ℕ) (z d : Pt) :=
  let u := plus z d
  let r (y : ℤ) := if z.1=0 ∧ d.1≠0 then t (u.1,y) &&& t (0,y) else t (u.1,y)
  if z.2=0 ∧ d.2≠0 then r u.2 &&& r 0 else r u.2
def portal (t : Pt → ℕ) (z : Pt) :=
  respond (nextTo z) (liveAt z) (mix t z)
def edgeLayer : ℕ → Pt → ℕ
  | 0, _ => 0
  | k+1,z => fieldAt z &&& previous (portal (edgeLayer k) z)

set_option maxHeartbeats 950000
theorem ridged {n : ℕ} {b : Pt} (hn : 18≤n) (ob : OnBoard n b) : Box 8 (wall n b) := by
  simp only [Box,wall,ridge,OnBoard] at ob ⊢;omega

theorem within {n : ℕ} {x d : ℤ} (hn : 18≤n) (ox : 0≤x ∧ x<n)
    (unit : -1≤d ∧ d≤1) :
    (-8 ≤ ridge n x+d ∧ ridge n x+d ≤ 8) ↔ 0≤x+d ∧ x+d<n := by
  unfold ridge;omega

theorem next_ok {n : ℕ} {b d : Pt} (hn : 18≤n) (ob : OnBoard n b) (bd : Box 1 d) :
    nextTo (wall n b) d=true ↔ OnBoard n (plus b d) := by
  rw [nextTo,decide_eq_true_eq]
  simp only [wall,OnBoard]
  rw [←and_assoc (a:= -8≤ridge n b.1+d.1),
    within hn ⟨ob.1,ob.2.1⟩ ⟨bd.1,bd.2.1⟩,within hn ob.2.2 bd.2.2]
  tauto

theorem limits {z : Pt} (sz : Box 8 z) : Box 6 (first z) ∧ Box 6 (last z) := by
  simp only [Box,first,last,lo,hi] at sz ⊢;omega

theorem region_ok {n : ℕ} {b p : Pt} (hn : 18≤n) (ob : OnBoard n b) (bp : Box 6 p) :
    Inner (first (wall n b)) p (last (wall n b)) ↔ OnBoard n (plus b p) := by
  simp only [OnBoard,Inner,Box,first,last,lo,hi,wall,ridge] at ob bp ⊢;omega

theorem field_ok {n : ℕ} {w q b : Pt} (hn : 18≤n) (ob : OnBoard n b)
    (on : Pairs w q) :
    pick (fieldAt (wall n b)) w q ↔ OnBoard n (plus b w) ∧ OnBoard n (plus b q) := by
  obtain ⟨a,c⟩ := limits (ridged hn ob)
  rw [fieldAt,together_ok (pad_of on) a c a c,region_ok hn ob on.1,region_ok hn ob on.2]

theorem actual {n : ℕ} {q b : Pt} (ob : OnBoard n b) (oq : OnBoard n q) :
    OnBoard n (plus b (crop (sub q b))) := by
  simp only [OnBoard,crop,sat] at ob oq ⊢;omega

theorem real_field {n : ℕ} {w q b : Pt} (hn : 18≤n) (st : Start n w q b)
    (bw : Box 6 (sub w b)) : LocalBit (fieldAt (wall n b)) w q b := by
  apply (field_ok hn st.2.2.1 ⟨bw,crop_in _⟩).mpr
  rw [plus_sub]
  exact ⟨st.1,actual st.2.2.1 st.2.1⟩

private theorem shift {n : ℕ} {x v : ℤ} (hn : 18≤n)
    (ox : 0≤x ∧ x<n) (ov : 0≤v ∧ v<n) (step : -1≤v-x ∧ v-x≤1) :
    ridge n v = ridge n x + (v-x) ∨
      (ridge n x=0 ∧ v-x≠0 ∧ ridge n v=0) := by
  unfold ridge;omega

theorem mix_ok {n : ℕ} {w q b v : Pt} {t : Pt → ℕ}
    (hn : 18≤n) (ob : OnBoard n b) (ov : OnBoard n v) (adj : KAdj b v)
    (p : pick (mix t (wall n b) (sub v b)) w q) :
    pick (t (wall n v)) w q := by
  simp only [KAdj,abs_le] at adj
  have x := shift hn ⟨ob.1,ob.2.1⟩ ⟨ov.1,ov.2.1⟩ (by omega : -1≤v.1-b.1 ∧ v.1-b.1≤1)
  have y := shift hn ob.2.2 ov.2.2 (by omega : -1≤v.2-b.2 ∧ v.2-b.2≤1)
  have line (u : ℤ)
      (m : pick (if ridge n b.1=0 ∧ v.1-b.1≠0 then
        t (ridge n b.1+(v.1-b.1),u) &&& t (0,u)
        else t (ridge n b.1+(v.1-b.1),u)) w q) :
        pick (t (ridge n v.1,u)) w q := by
    rcases x with e|⟨a,c,e⟩
    · rw [e];split at m
      · exact (pAnd.mp m).1
      exact m
    · rw [e];rw [if_pos ⟨a,c⟩] at m;exact (pAnd.mp m).2
  unfold wall
  simp only [mix] at p
  rcases y with e|⟨a,c,e⟩
  · rw [e];split at p
    · exact line _ (pAnd.mp p).1
    exact line _ p
  · rw [e];rw [if_pos (show (wall n b).2=0 ∧ (sub v b).2≠0 from ⟨a,c⟩)] at p;exact line _ (pAnd.mp p).2

#print axioms field_ok
#print axioms mix_ok
end KQKLab.Push
