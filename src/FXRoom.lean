import FXSpec
import FXTwo

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt depth)
open KQKLab.Local KQKLab.Play KQKLab.Wall
namespace KQKLab.Crest
set_option maxHeartbeats 700000

private theorem face {n s k : ℕ} {w q b : Pt} {h : ℤ}
    (big : 8 ≤ s ∧ 2*s ≤ n ∧ n ≤ 2*s+1) (pos : 1 ≤ k) (st : Start n w q b)
    (clk : h+k+2*(s:ℤ)+2=2*(n:ℤ)) (win : Win n k w q b) (edge : b.1+1=n)
    (gap : (k:ℤ)+toll (stage k) (sub w b) (sub q b) ≤ b.1-w.1)
    (band : -h ≤ w.2+b.2-2*s ∧ w.2+b.2-2*s ≤ h)
    (last : k=1 → w.1+2 ≤ b.1) : False := by
  have sep := distanceClock (by omega) st win
  simp only [max_le_iff,abs_le] at sep
  have oq := st.2.1.2.1
  have no : ¬(0 < (sub q b).1) := by simp;omega
  simp only [toll,decide_eq_false no,Bool.and_false,Bool.false_eq_true,if_false] at gap
  by_cases one : k=1
  · have dist := last one
    subst k
    have exactGap : (sub w b).1 = -2 ∧ -2 ≤ (sub w b).2 ∧ (sub w b).2 ≤ 2 := by
      simp;omega
    simp only [show stage 1 = .one by rfl, if_pos exactGap] at gap
    split at gap
    · rename_i mask
      simp only [Bool.and_eq_true,decide_eq_true_eq] at mask
      have info := mask.2
      exact eastLast (by omega) st edge (by omega) (by omega) (by omega) win
    · omega
  by_cases two : k=2
  · subst k
    have transverse : ¬((sub w b).2 < -3 ∨ 3 < (sub w b).2) := by simp;omega
    simp only [show stage 2 = .two by rfl,if_neg transverse] at gap
    split at gap
    · rename_i near
      omega
    split at gap
    · rename_i exactGap
      split at gap
      · rename_i mask
        simp only [Bool.and_eq_true,decide_eq_true_eq] at mask
        have info := mask.2
        rcases info with a|a
        · exact eastTwo (by omega) st edge (by omega) (by omega) (by omega)
            (by omega) (by omega) win
        · exact eastTwoNear (by omega) st edge (by omega) (by omega) (by omega) win
      · omega
    · rename_i far near
      omega
  · have order : (stage k = .even ∧ 4 ≤ k) ∨ (stage k = .odd ∧ 3 ≤ k) := by
      by_cases par : k%2=0
      · exact .inl ⟨by simp [stage,one,two,par],by omega⟩
      · exact .inr ⟨by simp [stage,one,two,par],by omega⟩
    rcases order with ⟨ev,hk⟩|⟨od,hk⟩
    · rw [ev] at gap
      change (k:ℤ)+(if w.1-b.1 ≤ -4 then 2 else 0) ≤ b.1-w.1 at gap
      split at gap <;> omega
    · rw [od] at gap
      change (k:ℤ)+(if w.1-b.1 ≤ -4 then 2 else if w.1-b.1 = -3 then 1 else 0) ≤ b.1-w.1 at gap
      split_ifs at gap <;> omega

open DeepArrival.FileMirror in
private theorem strip {n s k : ℕ} {w q b : Pt} {h : ℤ}
    (big : 8 ≤ s ∧ 2*s ≤ n ∧ n ≤ 2*s+1) (pos : 1 ≤ k) (st : Start n w q b)
    (clk : h+k+2*(s:ℤ)+2=2*(n:ℤ)) (win : Win n k w q b)
    (box : Box h (sum s w b))
    (east : (sum s w b).1 + toll (stage k) (sub w b) (sub q b) ≤ h)
    (west : -(sum s w b).1 + toll (stage k) (mirror (sub w b)) (mirror (sub q b)) ≤ h) :
    (k=1 → ¬(w.1+2 ≤ b.1 ∨ b.1+2 ≤ w.1)) ∧ (2 ≤ k → 1 ≤ b.1 ∧ b.1+1<n) := by
  have ob := st.2.2.1
  simp [Box,sum,OnBoard] at box ob east west
  have right (edge : b.1+1=n) (last : k=1 → w.1+2 ≤ b.1) : False :=
    face big pos st clk win edge (by omega) (by omega) last
  have left (edge : b.1=0) (last : k=1 → b.1+2 ≤ w.1) : False := by
    have eq (v : Pt) : sub (rot n v) (rot n b) = mirror (sub v b) := by
      simp [rot,sub,mirror]
    apply face big pos (rotStart st) clk (rotateWin win)
    · simp [rot];omega
    · rw [eq,eq];simp only [rot];omega
    · simp [rot];omega
    · simp [rot];omega
  constructor
  · rintro rfl (dist|dist)
    · exact right (rimLast (by omega) st dist win).1 (by omega)
    · have rim := rimLast (by omega) (rotStart st) (by simp [rot];omega) (rotateWin win)
      simp [rot] at rim
      exact left (by omega) (by omega)
  · intro hk
    have a : b.1≠0 := fun eq => left eq (by omega)
    have c : b.1+1≠n := fun eq => right eq (by omega)
    omega

theorem room {n s k : ℕ} {w q b : Pt} {h : ℤ}
    (big : 8 ≤ s ∧ 2*s ≤ n ∧ n ≤ 2*s+1) (pos : 2 ≤ k) (st : Start n w q b)
    (clk : h+k+2*(s:ℤ)+2=2*(n:ℤ))
    (g : Guard (stage k) h (Play.sum s w b) (sub w b) (sub q b))
    (win : Win n k w q b) : KCentral.depth n 1 b := by
  obtain ⟨box,e,wst,nth,sth⟩ := g
  have x := (strip big (by omega) st clk win box e wst).2 pos
  have box' : Box h (sum s w.swap b.swap) := ⟨box.2.2.1,box.2.2.2,box.1,box.2.1⟩
  have y := (strip big (by omega) (swapStart st) clk (KnightRun.swapWin win) box' nth sth).2 pos
  exact ⟨x.1,x.2,y.1,y.2⟩

theorem endgame {n s : ℕ} {w q b : Pt} {h : ℤ}
    (big : 8 ≤ s ∧ 2*s ≤ n ∧ n ≤ 2*s+1) (st : Start n w q b)
    (clk : h+1+2*(s:ℤ)+2=2*(n:ℤ))
    (g : Guard .one h (Play.sum s w b) (sub w b) (sub q b)) : ¬Win n 1 w q b := by
  intro win
  obtain ⟨box,e,wst,nth,sth⟩ := g
  have x := (strip big (by decide) st clk win box e wst).1 rfl
  have box' : Box h (sum s w.swap b.swap) := ⟨box.2.2.1,box.2.2.2,box.1,box.2.1⟩
  have y := (strip big (by decide) (swapStart st) clk (KnightRun.swapWin win) box' nth sth).1 rfl
  exact (KCentral.farStart st).elim (fun a => x (.inl a))
    (fun t => t.elim (fun a => x (.inr a)) y)

#print axioms room
#print axioms endgame
end KQKLab.Crest
