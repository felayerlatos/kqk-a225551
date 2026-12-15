import OXCenter
import OXLayerA
import OXLayerB
import OXLayerC
import OXLayerD
import OXSmall
import A225551
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Matrix
namespace KQKLab.Inner

/-! Strict refinement of the diameter by the depth of the white king. -/
set_option maxHeartbeats 1800000

def times (n d : ℕ) : Set ℕ :=
  {k | ∃ w q b, Start n w q b ∧ Inset n d w ∧ IsLeast {i | Win n i w q b} k}
noncomputable def worst (n d : ℕ) : ℕ := sSup (times n d)

theorem profile {n d : ℕ} (lo : 9≤n) (room : 2*d<n) : Law n d := by
  by_cases hi : n≤17
  · apply all_layers room hi
    rcases (show n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 ∨ n=16 ∨ n=17 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact proof9
    · exact proof10
    · exact proof11
    · exact proof12
    · exact proof13
    · exact proof14
    · exact proof15
    · exact proof16
    · exact proof17
  exact ⟨fun _ _ _ s i=>save (by omega) s i,diagonalLag (by omega) room⟩

theorem atCorner {n d : ℕ} (lo : 9≤n) (room : 2*d<n) :
    ∃ q b, Start n (d,d) q b ∧ IsLeast {i | Win n i (d,d) q b} (2*n-3-n/2-d) := by
  obtain ⟨upper,q,b,st,lag⟩ := profile lo room
  have ins : Inset n d (d,d) := by simp [Inset];omega
  refine ⟨q,b,st,upper _ _ _ st ins,?_⟩
  intro i win
  by_contra bad
  exact lag (KnightRun.liftBudget (show Win n i (d,d) q b from win) (by omega))

theorem greatestDepth {n d : ℕ} (lo : 9≤n) (room : 2*d<n) :
    IsGreatest (times n d) (2*n-3-n/2-d) := by
  obtain ⟨q,b,st,least⟩ := atCorner lo room
  have ins : Inset n d (d,d) := by simp [Inset];omega
  refine ⟨⟨_,q,b,st,ins,least⟩,?_⟩
  rintro i ⟨w,q,b,s,k,minimum⟩
  exact minimum.2 ((profile lo room).1 w q b s k)

theorem savesExactly {n d : ℕ} (lo : 9≤n) (room : 2*d<n) : worst n d + d = a n := by
  unfold worst
  rw [(greatestDepth lo room).csSup_eq,KQKLab.Result.diameter n lo]
  omega

/-- An extremal start must have its white king on the rim, not merely close. -/
theorem extremalEdge {n : ℕ} {w q b : Pt} (lo : 9≤n)
    (st : Start n w q b) (long : IsLeast {i | Win n i w q b} (a n)) :
    w.1=0 ∨ w.2=0 ∨ w.1=(n:ℤ)-1 ∨ w.2=(n:ℤ)-1 := by
  by_contra inside
  have on := st.1
  have ins : Inset n 1 w := by simp only [OnBoard,Inset,Nat.cast_one] at on ⊢;omega
  have h := long.2 ((profile lo (by omega : 2*1<n)).1 w q b st ins)
  rw [KQKLab.Result.diameter n lo] at h;omega

theorem middle75 :
    worst 75 37=73 ∧ Start 75 (37,37) (34,34) (39,38) ∧
    IsLeast {i | Win 75 i (37,37) (34,34) (39,38)} 73 := by
  have w := savesExactly (n:=75) (d:=37) (by decide) (by decide)
  rw [KQKLab.Result.on75.1] at w
  have c : Start 75 (37,37) (34,34) (39,38) ∧ ¬Win 75 72 (37,37) (34,34) (39,38) :=
    centerGame (s:=37) (by decide) (by decide)
  have ins : Inset 75 37 (37,37) := by simp [Inset]
  refine ⟨by omega,c.1,save (by decide) c.1 ins,?_⟩
  intro i win
  by_contra early
  exact c.2 (KnightRun.liftBudget (show Win 75 i (37,37) (34,34) (39,38) from win) (by omega))

theorem allSizes (n : ℕ) :
    a n = valueAt n ∧ (∀ w q b, Start n w q b → Win n (valueAt n) w q b) := by
  by_cases small : n≤8
  · exact tiny small
  have f : valueAt n=2*n-3-n/2 := by unfold valueAt;split_ifs <;> omega
  rw [f]
  exact ⟨KQKLab.Result.diameter _ (by omega), KQKLab.Result.allStarts _ (by omega)⟩

#print axioms savesExactly
#print axioms extremalEdge
#print axioms middle75
#print axioms allSizes
end KQKLab.Inner
