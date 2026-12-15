import OXTransport
import OXDeck
import OXInset
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch KQKLab.Crest
namespace KQKLab.Inner

set_option maxHeartbeats 1800000

/-- The corner strategy has no seat at this final depth. Change both
the queen and the black king, and use an independent six-level entrance. -/
theorem centerGame {n s : ℕ} (big : 8≤s) (odd : n=2*s+1) :
    Start n (s,s) ((s:ℤ)-3,(s:ℤ)-3) ((s:ℤ)+2,(s:ℤ)+1) ∧
    ¬Win n (2*s-2) (s,s) ((s:ℤ)-3,(s:ℤ)-3) ((s:ℤ)+2,(s:ℤ)+1) := by
  have start : Start n (s,s) ((s:ℤ)-3,(s:ℤ)-3) ((s:ℤ)+2,(s:ℤ)+1) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,centre_not_attacked ?_⟩ <;>
      simp only [OnBoard,ne_eq,Prod.ext_iff,KAdj,abs_le,DefenseLine] <;> omega
  refine ⟨start,tree_holds (s:=s) (by omega) start (by omega) (by decide) treeTest ?_⟩
  have a : Play.sum s (s,s) ((s:ℤ)+2,(s:ℤ)+1) = (2,1) := by
    simp only [Prod.ext_iff,Play.sum];omega
  have b : sub (s,s) ((s:ℤ)+2,(s:ℤ)+1) = (-2,-1) := by
    simp only [Prod.ext_iff,sub];omega
  have c : sub ((s:ℤ)-3,(s:ℤ)-3) ((s:ℤ)+2,(s:ℤ)+1) = (-5,-4) := by
    simp only [Prod.ext_iff,sub];omega
  rw [a,b,c];decide

theorem diagonalLag {n d : ℕ} (hn : 16≤n) (room : 2*d<n) :
    ∃ q b, Start n (d,d) q b ∧ ¬Win n (2*n-4-n/2-d) (d,d) q b := by
  by_cases low : d<n/2
  · exact lag hn low
  rw [show 2*n-4-n/2-d=2*d-2 by omega]
  exact ⟨_,_,centerGame (n:=n) (s:=d) (by omega) (by omega)⟩

#print axioms centerGame
#print axioms diagonalLag
end KQKLab.Inner
