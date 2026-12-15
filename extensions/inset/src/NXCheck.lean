import A225551
open OMA.S_oeis_a225551 KQKLab.Result

example : ∀ n : ℕ, 8 < n → (a n : ℤ) = 2 * n - 3 - ((n / 2 : ℕ) : ℤ) :=
  OMA.S_oeis_a225551.main
example (n : ℕ) (h : 8<n) : ∀ w q b, Start n w q b → Win n (2*n-3-n/2) w q b :=
  allStarts n h
example : a 8 = 10 := KQKLab.Matrix.boundary
example : a 9 = 11 := diameter 9 (by decide)
example : a 15 = 20 := diameter 15 (by decide)
example : a 16 = 21 := diameter 16 (by decide)
example : a 17 = 23 := diameter 17 (by decide)
example : a 18 = 24 := diameter 18 (by decide)
example : a 74 = 108 := diameter 74 (by decide)
example : a 75 = 110 := on75.1
example : a 76 = 111 := diameter 76 (by decide)
example : a 1000 = 1497 := diameter 1000 (by decide)
example : Start 75 (0,0) (0,73) (38,38) ∧
    Win 75 110 (0,0) (0,73) (38,38) ∧ ¬ Win 75 109 (0,0) (0,73) (38,38) :=
  ⟨summit75.1,on75.2.1,summit75.2.2⟩

#check KQKLab.Matrix.boundary
#print axioms KQKLab.Matrix.boundary
#check KQKLab.Matrix.solved
#print axioms KQKLab.Matrix.solved
#check KQKLab.Result.summitGame
#print axioms KQKLab.Result.summitGame
#check KQKLab.Push.force
#print axioms KQKLab.Push.force
#check KQKLab.Result.allStarts
#print axioms KQKLab.Result.allStarts
#check KQKLab.Result.sharp
#print axioms KQKLab.Result.sharp
#check KQKLab.Result.greatest
#print axioms KQKLab.Result.greatest
#check KQKLab.Result.diameter
#print axioms KQKLab.Result.diameter
#check KQKLab.Result.on75
#print axioms KQKLab.Result.on75
#check OMA.S_oeis_a225551.main
#print axioms OMA.S_oeis_a225551.main
