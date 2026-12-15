import JXMask
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

set_option maxHeartbeats 800000

theorem step_box {v d : Pt} (a : Box 6 v) (dir : d∈dirs) : Box 7 (go v d 1) := by
  have t : KAdj v (go v d 1) := adj_iff.mpr ⟨d,dir,rfl⟩
  simp only [KAdj,abs_le,Box] at a t ⊢; omega

theorem dir_box {d : Pt} (dir : d ∈ dirs) : Box 1 d := by
  have t : KAdj O (go O d 1) := adj_iff.mpr ⟨d,dir,rfl⟩
  simp [KAdj,abs_le,Box,O,go] at t ⊢;omega

private theorem mid_pad {q d : Pt} {k : ℕ} {t : Pt → Prop}
    (a : Box 6 q) (dir : d ∈ dirs)
    (safe : ∀ v, Box 7 v → t v → Box 6 v)
    (clear : ∀ j : ℕ, 1≤j → j<k → t (go q d j)) :
    ∀ j : ℕ, j ≤ k → Box 7 (go q d j) := by
  intro j
  induction j with
  | zero => intro _;simp [go,Box] at *;omega
  | succ j ih =>
    intro p
    rw [show go q d (j+1) = go (go q d j) d 1 by simp [go,add_mul,add_assoc]]
    apply step_box _ dir
    by_cases h : j=0
    · simpa [h,go] using a
    · exact safe _ (ih (by omega)) (clear _ (by omega) p)

private theorem between {q d : Pt} {k : ℕ} (a : Box 6 q) (dir : d ∈ dirs)
    (b : Box 6 (go q d k)) :
    k ≤ 2^4 ∧ ∀ j : ℕ, j<k → Box 6 (go q d j) := by
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at dir
  rcases dir with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> constructor
  all_goals first | (intro j hj; simp [Box,go] at a b ⊢;omega) | (simp [Box,go] at a b;omega)

private theorem travel_ok {w q d : Pt} {f a : ℕ} {blk : Pt → Prop}
    (on : Pairs w q) (dir : d ∈ dirs) (fit : Trim a)
    (openCell : ∀ v, Box 7 v → (pick f w v ↔ Box 6 v ∧ ¬blk v)) :
    pick (beam (lane d) f a 4) w q ↔ ∃ k : ℕ, 1≤k ∧ Box 6 (go q d k) ∧
    pick a w (go q d k) ∧ ∀ j : ℕ, 1≤j → j<k → ¬blk (go q d j) := by
  have step (j : ℕ) : addr w q + j*lane d = addr w (go q d j) := by
    simp only [addr,lane,go,Int.mul_add,←Int.mul_assoc,Int.mul_comm (j:ℤ) 14];omega
  have p {v} (t : Box 7 v) : Padded w v := ⟨(pad_of on).1,t⟩
  unfold pick
  rw [bit_beam (addr_pos on)]
  simp only [step]
  constructor
  · rintro ⟨k,m,_,hit,g⟩
    have pd:=mid_pad (t:=pick f w) (k:=k) on.2 dir
      (fun v h a => ((openCell v h).mp a).1) g
    refine ⟨k,m,(fit _ _ (p (pd _ le_rfl)) hit).2,hit,?_⟩
    intro j lo hi
    exact ((openCell _ (pd j hi.le)).mp (g _ lo hi)).2
  · rintro ⟨k,m,b,hit,g⟩
    obtain ⟨len,core⟩:=between on.2 dir b
    refine ⟨k,m,len,hit,?_⟩
    intro j lo hi
    have t := core _ hi
    exact (openCell _ (pad_of ⟨on.1,t⟩).2).mpr ⟨t,g _ lo hi⟩

theorem vision_ok {w q v : Pt} (on : Pairs w q) (bv : Box 6 v) :
    pick (vision v) w q ↔ Attacked w q v := by
  have fit : Trim (qs v v) := fun _ _ pd hit => ((areaQ pd bv bv).mp hit).1
  have eq {p : Pt} (bp : Box 6 p) : pick (qs v v) w p ↔ p = v := by
    have on' : Pairs w p := ⟨on.1,bp⟩
    rw [areaQ (pad_of on') bv bv,and_iff_right on']
    simp [Inner,Prod.ext_iff];omega
  have op (x : Pt) (hx : Box 7 x) : pick freeQ w x ↔ Box 6 x ∧ ¬x=w := by
    rw [freeQ_ok ⟨(pad_of on).1,hx⟩,show Pairs w x ↔ Box 6 x from and_iff_right on.1,
      ne_comm]
  unfold vision light pick
  rw [bit_gather]
  have il : ∀ d : Pt, idx 13 d = lane d := fun d => rfl
  simp only [il]
  constructor
  · rintro ⟨d,dir,p⟩
    obtain ⟨k,lo,b,h,c⟩ := (travel_ok on dir fit op).mp p
    exact ⟨d,dir,k,lo,((eq b).mp h).symm,c⟩
  · rintro ⟨d,dir,k,lo,rfl,c⟩
    exact ⟨d,dir,(travel_ok on dir fit op).mpr ⟨k,lo,bv,(eq bv).mpr rfl,c⟩⟩

theorem x_ok {w q : Pt} (on : Pairs w q) : pick qx w q ↔ mid q.1 := by
  rw [qx,areaQ (pad_of on) (by simp [Box]) (by simp [Box]),and_iff_right on]
  simp only [Inner,mid,Pairs,Box] at *;omega

theorem y_ok {w q : Pt} (on : Pairs w q) : pick qy w q ↔ mid q.2 := by
  rw [qy,areaQ (pad_of on) (by simp [Box]) (by simp [Box]),and_iff_right on]
  simp only [Inner,mid,Pairs,Box] at *;omega

theorem home_ok {w q : Pt} (on : Pairs w q) : pick home w q ↔ Box 5 q := by
  rw [home,pAnd,x_ok on,y_ok on]
  unfold Box mid;omega

theorem direct_ok {a : ℕ} {w q : Pt} (on : Pairs w (crop q)) (fit : Trim a)
    (hit : pick (direct a) w (crop q)) :
    ∃ p, Box 6 p ∧ Compatible q p ∧ pick a w p ∧
       Reach (fun z => z=w ∨ z=O) (crop q) p := by
  have op (x : Pt) (hx : Box 7 x) :
      pick freePath w x ↔ Box 6 x ∧ ¬(x=w ∨ x=O) := by
    rw [freePath_ok ⟨(pad_of on).1,hx⟩,
       show Pairs w x ↔ Box 6 x from and_iff_right on.1,ne_comm (a:=w)]
    tauto
  unfold direct pick at hit
  rw [bit_gather] at hit
  obtain ⟨d,dir,root,go32⟩ := (show ∃ d∈dirs, pick (roots d) w (crop q) ∧
      pick (beam (lane d) freePath (a &&& ends d) 4) w (crop q) from
      by obtain ⟨d,r,b⟩:=hit;exact ⟨d,r,pAnd.mp b⟩)
  have trim : Trim (a &&& ends d) := fun w p pd v => fit w p pd (pAnd.mp v).1
  obtain ⟨k,lo,b,h,c⟩ := (travel_ok on dir trim op).mp go32
  obtain ⟨m,l⟩ := pAnd.mp h
  refine ⟨_,b,?_,m,d,dir,k,lo,rfl,c⟩
  have pair : Pairs w (go (crop q) d k) := ⟨on.1,b⟩
  unfold ends at l
  split at l
  next x => exact .inl ⟨by simp [go,x],(y_ok pair).mp l⟩
  next x =>
    split at l
    next y => exact .inr (.inl ⟨by simp [go,y],(x_ok pair).mp l⟩)
    next y =>
      have t : pick home w (crop q) := by simpa [roots,x,y] using root
      exact .inr (.inr ⟨(home_ok on).mp t,(home_ok pair).mp l⟩)

#print axioms vision_ok
#print axioms direct_ok
end KQKLab.Push
