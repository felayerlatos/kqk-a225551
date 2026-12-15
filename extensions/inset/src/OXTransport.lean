import OXRays
import GXSummit
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch KQKLab.Crest
namespace KQKLab.Inner

open KQKLab.Play
open KCentral (placed depth nextStart)
set_option maxHeartbeats 2200000
set_option maxRecDepth 7200

private theorem lookup {rows next : Level} {h : ℤ} {X w q : Pt}
    (table : rows.all (inspectBand h next) = true) (card : listed rows X w q=true) :
    Box 8 (sub X w) ∧ inspectKing h next X w q=true ∧
    (scanRays h next X w q=true ∨
      ∃ bad, shortList h X w bad=true ∧ scanTargets h next X w q bad=true) := by
  obtain ⟨r,mem,facts⟩ := List.any_eq_true.mp card
  simp only [Bool.and_eq_true,beq_iff_eq] at facts
  obtain ⟨⟨rfl,rfl⟩,m⟩ := facts
  have inside : q∈r.qs := by simpa using m
  have good := List.all_eq_true.mp table r mem
  obtain ⟨both,all⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨smallX,short⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨king,queen⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all q inside)
  refine ⟨small_ok.mp smallX,king,?_⟩
  cases a : r.near with
  | none => left;simpa [a] using queen
  | some bad => exact .inr ⟨bad,by simpa [a] using short,by simpa [a] using queen⟩

private theorem royal {h : ℤ} {next : Level} {s : ℕ} {W w q b : Pt}
    (hi : 2≤h) (far : Far W b) (ne : W≠q) (step : KAdj w W)
    (all : inspectKing h next (sum s w b) (sub w b) (sub q b)=true) :
    Escape (resumeAt next) (h+1) (sum s W b) (sub W b) (sub q b) := by
  have e : KAdj O (sub W w) := by
    simp only [KAdj,abs_le,Prod.ext_iff,O,sub,ne_eq] at step ⊢;omega
  have t := List.all_eq_true.mp all _ (dir_mem e)
  have y : plus (sum s w b) (sub W w) = sum s W b := by
    simp only [sum,plus,Prod.ext_iff];omega
  have u : plus (sub w b) (sub W w) = sub W b := by
    simp only [plus,sub,Prod.ext_iff];omega
  have diff : sub W b ≠ sub q b := by simpa [sub,ne_eq,Prod.ext_iff] using ne
  rw [u,y,beq_eq_false_iff_ne.mpr diff,Bool.false_or] at t
  exact inspect_ok hi (by simp [Far] at far ⊢;omega) diff t

private theorem glide {h : ℤ} {next : Level} {s : ℕ} {w q Q b : Pt}
    (hi : 2≤h) (far : Far w b) (ne : w≠Q) (diff : Q≠b)
    (mv : Reach (fun r=> r=w ∨ r=b) q Q)
    (check : scanRays h next (sum s w b) (sub w b) (sub q b)=true ∨
      ∃ bad, shortList h (sum s w b) (sub w b) bad=true ∧
        scanTargets h next (sum s w b) (sub w b) (sub q b) bad=true) :
    Escape (resumeAt next) (h+1) (sum s w b) (sub w b) (sub Q b) := by
  have f : Far (sub w b) O := by simp [Far] at far ⊢;omega
  have dis : sub w b≠sub Q b := by simpa [sub,ne_eq,Prod.ext_iff] using ne
  have nz : sub Q b≠O := by simp [sub,O,Prod.ext_iff] at diff ⊢;omega
  rcases check with hit|⟨bad,ok,hit⟩
  · obtain ⟨a,dir,k,pos,eq,path⟩ := mv
    have endpt : sub Q b=tip (sub q b) a k := by
      rw [eq];simp only [tip,sub,Prod.ext_iff];omega
    have t := List.all_eq_true.mp hit a dir
    rw [endpt]
    refine line_ok hi f dir (by unfold limit;omega) pos ?_ t
    intro i lo up
    by_cases last : i=k
    · subst i;rw [←endpt];exact ⟨dis.symm,nz⟩
    have safe := path i lo (by omega)
    simp only [tip,sub,Prod.ext_iff,O,ne_eq] at safe ⊢;omega
  have line := queenLine mv
  exact target_ok hi f dis nz (by simp [DefenseLine] at line ⊢;omega) ok hit

/-- The tree has no axioms about chess: its ray check uses the actual
path of each WMove. In particular neither king can be crossed. -/
theorem tree_holds {tree : List Level} {n s k : ℕ} {h : ℤ} {w q b : Pt}
    (big : 8≤s ∧ 2*s≤n ∧ n≤2*s+1) (st : Start n w q b)
    (clk : h+k+2*(s:ℤ)+2=2*(n:ℤ)) (hi : 2≤h)
    (table : verifyTree h tree=true)
    (card : listed (tree.headD []) (sum s w b) (sub w b) (sub q b)=true) :
    ¬Win n k w q b := by
  induction k generalizing tree h w q b with
  | zero => exact id
  | succ k ih =>
    cases tree with
    | nil => simp [listed] at card
    | cons l tail =>
      rw [verifyTree,Bool.and_eq_true] at table
      obtain ⟨box,king,queen⟩ := lookup table.1 card
      have room : depth n 1 b := by
        simp only [Box,sum,depth] at box ⊢;omega
      rintro ⟨W,Q,mv,_,all⟩
      obtain ⟨_,_,ne,diff,far⟩ := placed st mv
      have esc : Escape (resumeAt (tail.headD [])) (h+1) (sum s W b) (sub W b) (sub Q b) := by
        rcases mv with km|qm
        · have eq := km.1
          subst Q
          exact royal hi far ne km.2.2.1 king
        have eq := qm.1
        subst W
        exact glide hi far ne diff qm.2.2.2.2 queen
      obtain ⟨v,leg,res⟩ := transport room esc
      obtain ⟨free,win⟩ := all v leg
      have next := nextStart st mv leg free
      obtain ⟨line,old|item⟩ := res.resolve_left free
      · apply stable checked bounds big next (h:=h+1) (by omega) ⟨line,old⟩ _ win
        have adj := leg.2.1
        simp only [Box,sum,KAdj,abs_le] at adj box ⊢;omega
      exact ih next (by omega) (by omega) table.2 item win

#print axioms tree_holds
end KQKLab.Inner
