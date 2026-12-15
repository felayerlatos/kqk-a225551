import OXDepth
import OXGap
open OMA.S_oeis_a225551 KQKLab.Inner
example (n d : ℕ) (lo : 9≤n) (room : 2*d<n) :
    IsGreatest {k | ∃ w q b, Start n w q b ∧ Inset n d w ∧ IsLeast {i | Win n i w q b} k}
      (2*n-3-n/2-d) := greatestDepth lo room
example (n d : ℕ) (lo : 9≤n) (room : 2*d<n) : worst n d + d = a n :=
  savesExactly lo room
example (n d : ℕ) (lo : 9≤n) (room : 2*d<n) :
    ∃ q b, Start n (d,d) q b ∧ IsLeast {i | Win n i (d,d) q b} (2*n-3-n/2-d) :=
  atCorner lo room
example : worst 75 37 = 73 ∧ Start 75 (37,37) (34,34) (39,38) ∧
    IsLeast {i | Win 75 i (37,37) (34,34) (39,38)} 73 := middle75
example : a 0=0 := (allSizes 0).1
example : a 1=0 := (allSizes 1).1
example : a 2=0 := (allSizes 2).1
example : a 3=1 := (allSizes 3).1
example : a 4=4 := (allSizes 4).1
example : a 5=6 := (allSizes 5).1
example : a 6=7 := (allSizes 6).1
example : a 7=8 := (allSizes 7).1
example : a 8=10 := (allSizes 8).1
example : IsGreatest (fixedTimes 9 (0,0)) 11 ∧ IsGreatest (fixedTimes 9 (2,0)) 10 := different
#check KQKLab.Inner.different
#print axioms KQKLab.Inner.different
#check KQKLab.Inner.profile
#print axioms KQKLab.Inner.profile
#check KQKLab.Inner.atCorner
#print axioms KQKLab.Inner.atCorner
#check KQKLab.Inner.greatestDepth
#print axioms KQKLab.Inner.greatestDepth
#check KQKLab.Inner.savesExactly
#print axioms KQKLab.Inner.savesExactly
#check KQKLab.Inner.extremalEdge
#print axioms KQKLab.Inner.extremalEdge
#check KQKLab.Inner.centerGame
#print axioms KQKLab.Inner.centerGame
#check KQKLab.Inner.middle75
#print axioms KQKLab.Inner.middle75
#check KQKLab.Inner.allSizes
#print axioms KQKLab.Inner.allSizes
