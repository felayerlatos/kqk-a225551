import OXReturn
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch KQKLab.Crest
namespace KQKLab.Inner

/-! Finite white-move verification with an exact blocking rule and
a proved infinite tail. A reply is allowed either to enter an older
parity certificate or to visit a recorded node of the next layer. -/
set_option maxRecDepth 6000
set_option maxHeartbeats 2500000

structure Band where
  X : Pt
  w : Pt
  qs : List Pt
  near : Option (List Pt)
abbrev Level := List Band

def listed (rows : Level) (X w q : Pt) : Bool :=
  rows.any fun r => r.X == X && r.w == w && r.qs.contains q
def resumeAt (rows : Level) : Policy := fun h X w q =>
  defend sheets h X w q ∨ listed rows X w q = true

def inspectMove (h : ℤ) (next : Level) (Y u p : Pt) : Bool :=
  settles h Y u p ||
    KQKLab.Tile.dirs.any fun d =>
      wide u d && !ray p d && listed next (plus Y d) (sub u d) (sub p d)

theorem prior {next : Level} {h : ℤ} {Y u p : Pt}
    (e : Escape (defend sheets) h Y u p) : Escape (resumeAt next) h Y u p := by
  obtain ⟨d,f,t,a|⟨b,c⟩⟩ := e
  · exact ⟨d,f,t,.inl a⟩
  exact ⟨d,f,t,.inr ⟨b,.inl c⟩⟩

theorem inspect_ok {h : ℤ} {next : Level} {Y u p : Pt}
    (hi : 2≤h) (f : Far u O) (ne : u≠p) (hit : inspectMove h next Y u p = true) :
    Escape (resumeAt next) (h+1) Y u p := by
  simp only [inspectMove,Bool.or_eq_true] at hit
  rcases hit with a|a
  · exact prior (settles_ok hi f ne (twin_self p) a)
  obtain ⟨d,mem,t⟩ := List.any_eq_true.mp a
  simp only [Bool.and_eq_true,wide_ok,Bool.not_eq_true',←Bool.not_eq_true,ray_ok] at t
  exact ⟨d,from_dirs mem,t.1.1,.inr ⟨t.1.2,.inr t.2⟩⟩

def inspectLine (h : ℤ) (next : Level) (X w q a : Pt) (i : ℕ) : ℕ → Bool
  | 0 => settles h X w (tip q a i)
  | r+1 =>
    let p := tip q a i
    (p==w || p==O) ||
      (inspectMove h next X w p && inspectLine h next X w q a (i+1) r)

theorem line_ok {h : ℤ} {next : Level} {X w q a : Pt} {i r k : ℕ}
    (hi : 2≤h) (f : Far w O) (dir : a∈OMA.S_oeis_a225551.dirs)
    (bound : i+r=limit q) (le : i≤k)
    (clear : ∀ t, i≤t → t≤k → tip q a t≠w ∧ tip q a t≠O)
    (hit : inspectLine h next X w q a i r=true) :
    Escape (resumeAt next) (h+1) X w (tip q a k) := by
  induction r generalizing i with
  | zero =>
    rw [inspectLine] at hit
    exact prior (settles_ok hi f (clear k le le_rfl).1.symm
      (farEnd dir (by omega) le) hit)
  | succ r ih =>
    rw [inspectLine] at hit
    obtain ⟨ne,nz⟩ := clear i le_rfl le
    simp only [Bool.or_eq_true,beq_iff_eq,ne,nz,or_self,false_or,Bool.and_eq_true] at hit
    by_cases last : i=k
    · subst i; exact inspect_ok hi f ne.symm hit.1
    exact ih (i:=i+1) (by omega) (by omega) (fun t a b=>clear t (by omega) b) hit.2

def scanRays (h : ℤ) (next : Level) (X w q : Pt) :=
  OMA.S_oeis_a225551.dirs.all fun a =>
    inspectLine h next X w q a 1 (limit q-1)

/-- Faster where only finitely many exact targets miss the old certificate.
All other targets, including distant ones, must be paid for uniformly. -/
def shortList (h : ℤ) (X w : Pt) (bad : List Pt) :=
  bad.all (small 4) && queens.all fun P => bad.contains P || direct (h+1) X w P
def scanTargets (h : ℤ) (next : Level) (X w q : Pt) (bad : List Pt) :=
  bad.all fun p => !ray q p || inspectMove h next X w p

theorem target_ok {h : ℤ} {next : Level} {X w q p : Pt} {bad : List Pt}
    (hi : 2≤h) (f : Far w O) (ne : w≠p) (nz : p≠O) (line : DefenseLine q p)
    (table : shortList h X w bad=true) (hits : scanTargets h next X w q bad=true) :
    Escape (resumeAt next) (h+1) X w p := by
  obtain ⟨P,mem,l⟩ := queen_rep nz
  obtain ⟨smallB,paidB⟩ := Bool.and_eq_true_iff.mp table
  have test := List.all_eq_true.mp paidB _ mem
  simp only [Bool.or_eq_true] at test
  rcases test with a|a
  · have inside : P∈bad := by simpa using a
    have e := same_mark l rfl (small_ok.mp (List.all_eq_true.mp smallB _ inside))
    subst P
    have t := List.all_eq_true.mp hits _ inside
    rw [ray_ok.mpr line,Bool.not_true,Bool.false_or] at t
    exact inspect_ok hi f ne t
  exact prior (direct_ok (by omega) f ne l a)

def inspectKing (h : ℤ) (next : Level) (X w q : Pt) : Bool :=
  KQKLab.Tile.dirs.all fun a =>
    plus w a == q || inspectMove h next (plus X a) (plus w a) q
def inspectBand (h : ℤ) (next : Level) (r : Band) : Bool :=
  small 8 (sub r.X r.w) &&
  (match r.near with
   | some bad => shortList h r.X r.w bad
   | none => true) &&
  r.qs.all fun q =>
    inspectKing h next r.X r.w q &&
    match r.near with
    | some bad => scanTargets h next r.X r.w q bad
    | none => scanRays h next r.X r.w q

def verifyTree : ℤ → List Level → Bool
  | _, [] => true
  | h, rows::rest =>
    (rows.all (inspectBand h (rest.headD []))) && verifyTree (h+1) rest

#print axioms line_ok
#print axioms target_ok
end KQKLab.Inner
