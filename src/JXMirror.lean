import KBase
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt)
open KnightRun (swapWin)
open private KnightRun.swapAttack KnightRun.swapAdj from SolRules
open DeepArrival.FileMirror (rot rotateWin)
namespace KQKLab.Push

def flip (n : ℕ) (e : Bool) (x : ℤ) := if e then (n:ℤ)-1-x else x
def fold (n : ℕ) (ex ey : Bool) (p : Pt) : Pt := (flip n ex p.1,flip n ey p.2)

theorem trans_start {n : ℕ} {w q b : Pt} (h : Start n w q b) :
    Start n w.swap q.swap b.swap := by
  have on {p : Pt} (o : OnBoard n p) : OnBoard n p.swap := ⟨o.2.2.1,o.2.2.2,o.1,o.2.1⟩
  obtain ⟨a,d,c,e,f,g,i,t⟩ := h
  exact ⟨on a,on d,on c,fun z => e (congrArg Prod.swap z),
    fun z => f (congrArg Prod.swap z),fun z => g (congrArg Prod.swap z),
    fun z => i ((KnightRun.swapAdj ..).mp z),fun z => t (KnightRun.swapAttack z)⟩

theorem trans_back {n k : ℕ} {w q b : Pt} (h : Win n k w.swap q.swap b.swap) :
    Win n k w q b := swapWin h

open DeepArrival.FileMirror in
private theorem reflect_start {n : ℕ} {w q b : Pt} (st : Start n w q b) :
    Start n (rot n w) (rot n q) (rot n b) := by
  simp only [Start,ne_eq,board,adj,rotEq] at st ⊢
  obtain ⟨a,d,c,e,f,g,i,t⟩ := st
  exact ⟨a,d,c,e,f,g,i,fun h => t (by simpa using attack (n:=n) h)⟩

theorem fold_start {n : ℕ} (ex ey : Bool) {w q b : Pt} (h : Start n w q b) :
    Start n (fold n ex ey w) (fold n ex ey q) (fold n ex ey b) := by
  cases ex <;> cases ey
  · exact h
  · exact trans_start (reflect_start (trans_start h))
  · exact reflect_start h
  · exact trans_start (reflect_start (trans_start (reflect_start h)))

private theorem fold_win {n k : ℕ} (ex ey : Bool) {w q b : Pt} (h : Win n k w q b) :
    Win n k (fold n ex ey w) (fold n ex ey q) (fold n ex ey b) := by
  cases ex <;> cases ey
  · exact h
  · exact swapWin (rotateWin (swapWin h))
  · exact rotateWin h
  · exact swapWin (rotateWin (swapWin (rotateWin h)))

theorem fold_back {n k : ℕ} (ex ey : Bool) {w q b : Pt}
    (h : Win n k (fold n ex ey w) (fold n ex ey q) (fold n ex ey b)) :
    Win n k w q b := by
  have inv (p : Pt) : fold n ex ey (fold n ex ey p) = p := by
    cases ex <;> cases ey <;> simp [fold,flip]
  simpa only [inv] using fold_win ex ey h

#print axioms fold_start
#print axioms fold_back
#print axioms trans_start
#print axioms trans_back
end KQKLab.Push
