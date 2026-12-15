import HXBits

namespace KQKLab.Matrix

private theorem offset (i d : ℤ) (r j : ℕ) :
    i + (2:ℤ)^r*d + j*d = i + ((2^r+j : ℕ):ℤ)*d := by
  simp [add_mul,add_assoc]

theorem bit_swept {pass r : ℕ} {i d : ℤ} (hi : 0 ≤ i) :
    bit (swept d pass r) i ↔ ∀ j : ℕ, 1 ≤ j → j ≤ 2^r → bit pass (i+j*d) := by
  induction r generalizing i with
  | zero =>
    rw [swept,bit_read hi,pow_zero]
    constructor
    · intro h j lo up
      rw [show j=1 by omega];simpa using h
    · intro h;simpa using h 1 (by decide) (by decide)
  | succ r ih =>
    rw [swept,bit_and,ih hi,pow_succ]
    have pos : 1 ≤ (2:ℕ)^r := Nat.two_pow_pos r
    have mid (h : bit pass (i+((2^r:ℕ):ℤ)*d)) : 0 ≤ i + (2:ℤ)^r*d := by
      simpa using h.1
    constructor
    · rintro ⟨first,tail⟩ j lo up
      by_cases early : j ≤ 2^r
      · exact first j lo early
      have start := mid (first _ pos le_rfl)
      rw [bit_read hi,ih start] at tail
      have h := tail (j-2^r) (by omega) (by omega)
      rw [offset,show 2^r+(j-2^r)=j by omega] at h
      exact h
    · intro whole
      refine ⟨fun j lo up => whole j lo (by omega),?_⟩
      have start := mid (whole _ pos (by omega))
      rw [bit_read hi,ih start]
      intro j lo up
      rw [offset]
      exact whole _ (by omega) (by omega)

/-- A second-half lookup is made only after the first half was swept.
Its endpoint bit certifies nonnegativity even when the stride is negative. -/
theorem bit_beam {pass target r : ℕ} {i d : ℤ} (hi : 0 ≤ i) :
    bit (beam d pass target r) i ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2^r ∧
      bit target (i+k*d) ∧ ∀ j : ℕ, 1 ≤ j → j < k → bit pass (i+j*d) := by
  induction r generalizing i with
  | zero =>
    rw [beam,bit_read hi,pow_zero]
    constructor
    · intro hit
      exact ⟨1,le_rfl,le_rfl,by simpa using hit,by intro j lo up;omega⟩
    · rintro ⟨k,lo,up,hit,_⟩
      rw [show k=1 by omega] at hit
      simpa using hit
  | succ r ih =>
    rw [beam,bit_or,bit_and,bit_swept hi,bit_read hi,ih hi,pow_succ]
    have pos : 1 ≤ (2:ℕ)^r := Nat.two_pow_pos r
    have mid (h : bit pass (i+((2^r:ℕ):ℤ)*d)) : 0 ≤ i + (2:ℤ)^r*d := by
      simpa using h.1
    constructor
    · rintro (⟨k,lo,up,hit,path⟩|⟨first,tail⟩)
      · exact ⟨k,lo,by omega,hit,path⟩
      obtain ⟨k,lo,up,hit,path⟩ := (ih (mid (first _ pos le_rfl))).mp tail
      rw [offset] at hit
      refine ⟨2^r+k,by omega,by omega,hit,?_⟩
      intro j jl ju
      by_cases early : j ≤ 2^r
      · exact first j jl early
      have h := path (j-2^r) (by omega) (by omega)
      rw [offset,show 2^r+(j-2^r)=j by omega] at h
      exact h
    · rintro ⟨k,lo,up,hit,path⟩
      by_cases early : k ≤ 2^r
      · exact .inl ⟨k,lo,early,hit,path⟩
      refine .inr ⟨fun j jl ju => path j jl (by omega),?_⟩
      apply (ih (mid (path _ pos (by omega)))).mpr
      refine ⟨k-2^r,by omega,by omega,?_,?_⟩
      · rw [offset,show 2^r+(k-2^r)=k by omega];exact hit
      · intro j jl ju
        rw [offset]
        exact path _ (by omega) (by omega)

#print axioms bit_swept
#print axioms bit_beam
end KQKLab.Matrix
