import GXFlow
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest

set_option maxHeartbeats 1400000

theorem likeSelf (p : Pt) : LikeQ p p := ⟨.inl rfl,fun _ _ => Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem same_mark {p P v : Pt} (r : LikeQ p P) (ev : P=v) (b : Box 4 v) : p=v := by
  subst v; exact same_near r.1 b

/-- A distant queen's negative unit file/rank can be recovered from the
three collinear ray tests. For near queens we use exact equality. -/
theorem neg_mark {p P : Pt} (r : LikeQ p P) :
    (p.1 = -1 ↔ P.1 = -1) ∧ (p.2 = -1 ↔ P.2 = -1) := by
  rcases r.1 with rfl|⟨a,b⟩
  · simp
  have m := r.2.1 (-1,-1) (by simp [Box])
  have t := r.2.1 (-1,0) (by simp [Box])
  have u := r.2.1 (0,-1) (by simp [Box])
  simp [Box,DefenseLine] at m t u a b
  constructor <;> constructor <;> intro e <;> omega

def payNow (M : Pack) (h : ℤ) (Y u P : Pt) : Bool :=
  if !wide u O || skip u P || capture u P then true
  else if h = 3 then sees (M .odd) true (snap 5 u) P Y
  else
    (if h = 4 then sees (M .even) false (snap 5 u) P Y
     else (region 2).any fun e => small (h-4) e &&
       sees (M (tint h)) false (snap 5 u) P (sub Y e))

theorem paid {M : Pack} {h : ℤ} {Y u p P : Pt} (hi : 3 ≤ h)
    (far : Far u O) (ne : u≠p) (r : LikeQ p P) (a : payNow M h Y u P = true) :
    Escape (defend M) h Y u p := by
  have sk : skip u P = false := by
    by_contra bad
    have eq : Box 4 u ∧ u=P := by simpa [skip] using bad
    exact ne (same_mark r eq.2.symm eq.1).symm
  by_cases eat : capture u P = true
  · have z : KAdj O P ∧ Far u P := by simpa [capture] using eat
    have t := adj_box z.1
    exact ⟨P,z.1,z.2,.inl (same_near r.1 (by unfold Box at t ⊢;omega)).symm⟩
  simp only [payNow,wide_ok.mpr far,sk,eat,Bool.not_true,Bool.false_or,
    Bool.false_eq_true,if_false] at a
  split at a
  · subst h;exact openLow r a
  split at a
  · subst h;exact openHigh (T:=Y) r (by decide) (by simp [Box]) a
  obtain ⟨e,_,ok⟩ := List.any_eq_true.mp a
  simp only [Bool.and_eq_true,small_ok] at ok
  apply openHigh r (by omega) _ ok.2
  simpa [Box,sub] using ok.1

def walks (M : Pack) (h : ℤ) (X w Q : Pt) (bad : List Pt) : Bool :=
  KQKLab.Tile.dirs.all fun a =>
    bad.contains (plus w a) || payNow M (h+1) (plus X a) (plus w a) Q

def flies (M : Pack) (h : ℤ) (X w : Pt) (bad : Pt → Bool) : Bool :=
  queens.all fun P => bad P || payNow M (h+1) X w P

theorem shortPath {M : Pack} {h : ℤ} {X w q Q : Pt} {hs : List Pt} {bad : Pt → Bool}
    (lo : 2 ≤ h) (hi : h ≤ 8) (b : Box 8 (sub X w))
    (r : LikeQ q Q) (walk : walks M h X w Q hs = true) (fly : flies M h X w bad = true)
    (wk : ∀ u, u ∈ hs → Escape (defend M) (h+1) (plus X (sub u w)) u q)
    (slide : ∀ p P, DefenseLine q p → Pass w q p → LikeQ p P → bad P = true →
      Escape (defend M) (h+1) X w p) : defend M h X w q := by
  apply path hi b
  rintro u p ⟨_,_,_,far,nz,ne,⟨a,rfl⟩|⟨eq,ray⟩⟩ pass
  · have eq : plus w (sub u w)=u := by simp [Prod.ext_iff]
    have step : KAdj O (sub u w) := by simp [KAdj,abs_le,Prod.ext_iff] at a ⊢;omega
    have ok := List.all_eq_true.mp walk _ (dir_mem step)
    rw [eq] at ok
    simp only [Bool.or_eq_true] at ok
    rcases ok with mem|hit
    · exact wk u (by simpa using mem)
    exact paid (by omega) far ne r hit
  · subst u
    rw [show plus X (sub w w)=X by simp [plus]]
    obtain ⟨P,mem,rp⟩ := queen_rep nz
    have f := List.all_eq_true.mp fly P mem
    simp only [Bool.or_eq_true] at f
    rcases f with what|ok
    · exact slide _ _ ray pass rp what
    exact paid (by omega) far ne rp ok

#print axioms shortPath
end KQKLab.Crest
