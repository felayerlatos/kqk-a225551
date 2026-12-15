import JXBase
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

/-! A lower approximation of winning WHITE positions. The dual
approximation is used for the opponent's choices. -/
def freeQ := diff all twins
def freePath := diff freeQ (qs O O)
def crown := ks (-5,-5) (5,5)
def postMask := diff (freePath &&& crown) (ks (-1,-1) (1,1))
def vision (d : Pt) := light 13 freeQ (qs d d)
def qx := qs (-5,-6) (5,6)
def qy := qs (-6,-5) (6,5)
def home := qx &&& qy
def thin := qs (-3,-6) (3,6) ||| qs (-6,-3) (6,3)
def aim (d : Pt) := qs (d.1,-6) (d.1,6) ||| qs (-6,d.2) (6,d.2)
def facing (d : Pt) := (home ||| aim d) &&& vision d
def kingZone (d : Pt) := ks (d.1-1,d.2-1) (d.1+1,d.2+1)
def attackMask := vision O &&& home
def initial := diff postMask attackMask
def strict := diff postMask (facing O)
/-- Covers every possible black response, including a queen capture. -/
def replies (d : Pt) := diff postMask (kingZone d ||| facing d)
def certain (d : Pt) := replies d &&& (home ||| thin)

def roots (d : Pt) := if d.1=0 ∨ d.2=0 then all else home
def ends (d : Pt) := if d.1=0 then qy else if d.2=0 then qx else home
def direct (m : ℕ) := gather fun d =>
  roots d &&& beam (lane d) freePath (m &&& ends d) 4
def previous (m : ℕ) :=
  initial &&& (hop 13 196 m ||| direct m)

def onLine (u : ℤ) := qs (u,-6) (u,6)
def onRank (u : ℤ) := qs (-6,u) (6,u)
def okX (d : ℤ) := if d=0 then all else diff all (onLine (-6*d))
def okY (d : ℤ) := if d=0 then all else diff all (onRank (-6*d))
def track (d : Pt) (m : ℕ) :=
  let s := -(196 * lane d)
  let first := diff (okX d.1 &&& okY d.2) (readAt m (s-lane d))
  let second := if d.1=0 then 0 else diff ((diff all qx) &&& okY d.2) (readAt m (s-14*d.2))
  let third := if d.2=0 then 0 else diff (okX d.1 &&& (diff all qy)) (readAt m (s-d.1))
  let fourth := if d.1=0 ∨ d.2=0 then 0 else diff (diff all (qx ||| qy)) (readAt m s)
  first ||| second ||| third ||| fourth
def respond (enabled : Pt → Bool) (live : ℕ) (t : Pt → ℕ) :=
  diff live (gather fun d => if enabled d then replies d &&& track d (t d) else 0)
def everywhere (_ : Pt) := true
def inOpen (t : Pt → ℕ) :=
  respond everywhere postMask t

def limited (t b : ℕ) : Bool := (t &&& b) == t
theorem included {t b : ℕ} (h : limited t b=true) {w q : Pt} (hit : pick t w q) :
    pick b w q := by
  have eq : (t &&& b) = t := by simpa [limited] using h
  exact (pAnd.mp (show pick (t &&& b) w q by rw [eq];exact hit)).2

theorem areaK {l u w q : Pt} (pd : Padded w q) (a : Box 6 l) (b : Box 6 u) :
    pick (ks l u) w q ↔ Pairs w q ∧ Inner l w u := by
  rw [ks,together_ok pd a b (by simp [Box]) (by simp [Box])]
  simp only [Inner,Pairs,Box] at *;omega

theorem areaQ {l u w q : Pt} (pd : Padded w q) (a : Box 6 l) (b : Box 6 u) :
    pick (qs l u) w q ↔ Pairs w q ∧ Inner l q u := by
  rw [qs,together_ok pd (by simp [Box]) (by simp [Box]) a b]
  simp only [Inner,Pairs,Box] at *;omega

theorem freeQ_ok {w q : Pt} (pd : Padded w q) :
    pick freeQ w q ↔ Pairs w q ∧ w≠q := by
  rw [freeQ,pDiff,all_ok pd,twins_ok pd];tauto

theorem freePath_ok {w q : Pt} (pd : Padded w q) :
    pick freePath w q ↔ Pairs w q ∧ w≠q ∧ q≠O := by
  rw [freePath,pDiff,freeQ_ok pd,areaQ pd (by simp [Box]) (by simp [Box])]
  have eq : Inner O q O ↔ q=O := by simp [O,Inner,Prod.ext_iff];omega
  rw [eq];tauto

theorem post_ok {w q : Pt} (pd : Padded w q) :
    pick postMask w q ↔ Box 5 w ∧ Box 6 q ∧ w≠q ∧ q≠O ∧ Far w O := by
  rw [postMask,pDiff,pAnd,crown,freePath_ok pd,areaK pd (by simp [Box]) (by simp [Box]),
    areaK pd (by simp [Box]) (by simp [Box])]
  simp only [Pairs,Box,Inner,Far,O] at *
  constructor
  · rintro ⟨⟨⟨_,ne,z⟩,⟨⟨_,q6⟩,b⟩⟩,no⟩
    exact ⟨b,q6,ne,z,by omega⟩
  · rintro ⟨bw,bq,ne,z,f⟩
    exact ⟨⟨⟨by omega,ne,z⟩,by omega⟩,by omega⟩

theorem post_trim : Trim postMask := by
  intro w q pd h
  obtain ⟨bw,bq,_⟩ := (post_ok pd).mp h
  simp only [Pairs,Box] at *;omega

theorem start_trim : Trim initial := fun _ _ pd h => post_trim _ _ pd (pDiff.mp h).1

#print axioms post_ok
end KQKLab.Push
