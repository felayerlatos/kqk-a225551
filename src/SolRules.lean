/-
Adapted from lefttosolve2/open-math-agents, statements/oeis-a225551.lean,
commit 7ce5ed01e7b1981f335f00b3f960deda6ea85c23 (credit: Sudharsan Rajendiran).
Changes in this repository: narrowed the imports, omitted the open-problem
placeholder, and added local supporting lemmas. See third_party/open-math-agents.
-/
module
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Ring.Int
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace OMA.S_oeis_a225551

/-- The square `s` lies on the `n × n` board. -/
def OnBoard (n : ℕ) (s : ℤ × ℤ) : Prop :=
  0 ≤ s.1 ∧ s.1 < n ∧ 0 ≤ s.2 ∧ s.2 < n

/-- King adjacency: distinct squares at Chebyshev distance at most `1`. -/
def KAdj (a b : ℤ × ℤ) : Prop :=
  a ≠ b ∧ |a.1 - b.1| ≤ 1 ∧ |a.2 - b.2| ≤ 1

/-- The line directions of the queen. -/
def dirs : List (ℤ × ℤ) :=
  [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)]

/-- A sliding move (or attack) along a line from `q` to `s`, where no square strictly between them
satisfies the blocking predicate `blk`. -/
def Slide (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) : Prop :=
  ∃ d ∈ dirs, ∃ k : ℕ, 1 ≤ k ∧ s = (q.1 + k * d.1, q.2 + k * d.2) ∧
    ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1 + j * d.1, q.2 + j * d.2)

/-- The queen on `q` reaches (moves to or attacks) `s`, with squares satisfying `blk` blocking lines. -/
def Reach (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) : Prop :=
  Slide blk q s

/-- The queen on `q` attacks the square `b` when the only other piece on the board is the white king
on `wk` (the black king is ignored, so it does not shield squares behind itself). -/
def Attacked (wk q b : ℤ × ℤ) : Prop :=
  Reach (fun s => s = wk) q b

/-- A legal Black king move from `bk` to `b` in the position `(wk, q, bk)`, Black to move;
`b = q` is a capture of the queen. -/
def BMove (n : ℕ) (wk q bk b : ℤ × ℤ) : Prop :=
  OnBoard n b ∧ KAdj bk b ∧ b ≠ wk ∧ ¬ KAdj b wk ∧ (b = q ∨ ¬ Attacked wk q b)

/-- A legal White move from `(wk, q, bk)` to `(wk', q', bk)`: a king move or a queen move. -/
def WMove (n : ℕ) (wk q bk wk' q' : ℤ × ℤ) : Prop :=
  (q' = q ∧ OnBoard n wk' ∧ KAdj wk wk' ∧ wk' ≠ q ∧ wk' ≠ bk ∧ ¬ KAdj wk' bk) ∨
  (wk' = wk ∧ OnBoard n q' ∧ q' ≠ wk ∧ q' ≠ bk ∧ Reach (fun s => s = wk ∨ s = bk) q q')

/-- `Win n k wk q bk`: with White to move in `(wk, q, bk)`, White can force checkmate within `k`
moves. After the White move Black is not stalemated (in check or has a move); every Black reply
must avoid capturing the queen and lead to a forced win in `k - 1`; checkmate is the case of no reply. -/
def Win (n : ℕ) : ℕ → ℤ × ℤ → ℤ × ℤ → ℤ × ℤ → Prop
  | 0, _, _, _ => False
  | k + 1, wk, q, bk => ∃ wk' q', WMove n wk q bk wk' q' ∧
      (Attacked wk' q' bk ∨ ∃ b, BMove n wk' q' bk b) ∧
      ∀ b, BMove n wk' q' bk b → b ≠ q' ∧ Win n k wk' q' b

/-- A legal starting position with White to move. -/
def Start (n : ℕ) (wk q bk : ℤ × ℤ) : Prop :=
  OnBoard n wk ∧ OnBoard n q ∧ OnBoard n bk ∧ wk ≠ q ∧ q ≠ bk ∧ wk ≠ bk ∧
    ¬ KAdj wk bk ∧ ¬ Attacked wk q bk

end OMA.S_oeis_a225551


namespace OMA.S_oeis_a225551.Rail
abbrev Sq := ℤ × ℤ
def Far (a b : ℤ) : Prop := a+2≤b ∨ b+2≤a
def Escape (n : ℕ) (b q f : ℤ) : Prop :=
  0≤f ∧ f<n ∧ (f=b-1 ∨ f=b+1) ∧ Far f q

private theorem rowSlide {blk : Sq → Prop} {v x y : ℤ} (hne : v≠x)
    (hfree : ∀ u, ¬blk (u,y)) : Slide blk (v,y) (x,y) := by
  by_cases h : v<x
  · refine ⟨(1,0),by decide,(x-v).toNat,by omega,?_,?_⟩
    · simp [Prod.ext_iff]; omega
    · intro j _ _; simpa using hfree (v+(j:ℤ))
  · refine ⟨(-1,0),by decide,(v-x).toNat,by omega,?_,?_⟩
    · simp [Prod.ext_iff]; omega
    · intro j _ _; simpa [sub_eq_add_neg] using hfree (v-(j:ℤ))

private theorem rowAtk {r : ℤ} (k q x : ℤ) (hne : q≠x) (hr : 2≤r) : Attacked (k,r) (q,1) (x,1) :=
  by unfold Attacked Reach; apply rowSlide hne; intro u; simp [Prod.ext_iff]; omega
private theorem downOne {r : ℤ} (k q x : ℤ) : Attacked (k,r) (q,1) (x,0) ↔ |x-q|≤1 := by
  constructor
  · rintro ⟨d,hd,t,ht,he,_⟩
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Prod.ext_iff,abs_le] at he ⊢ <;> omega
  · intro h
    have ha : x=q-1 ∨ x=q ∨ x=q+1 := by simp [abs_le] at h; omega
    rcases ha with e|e|e
    · refine ⟨(-1,-1),by decide,1,by decide,?_,?_⟩
      · simp [Prod.ext_iff]; omega
      · intro j hj hj'; omega
    · refine ⟨(0,-1),by decide,1,by decide,?_,?_⟩
      · simp [e]
      · intro j hj hj'; omega
    · refine ⟨(1,-1),by decide,1,by decide,?_,?_⟩
      · simp [Prod.ext_iff]; omega
      · intro j hj hj'; omega

/-- After K(k,2) the physical edge and the pre-existing queen fence leave
    exactly one or two geometric candidates (or none, which must be rejected). -/
theorem rail_replies (n : ℕ) (k q b x y : ℤ) {r : ℤ} (gap : Far b q) (hn : 4≤n) (hr : 2≤r) :
    BMove n (k,r) (q,1) (b,0) (x,y) ↔ y=0 ∧ Escape n b q x := by
  constructor
  · rintro ⟨hon,hstep,_,_,hq⟩
    simp [OnBoard] at hon
    simp [KAdj,Prod.ext_iff,abs_le] at hstep
    have hy : y=0 ∨ y=1 := by omega
    rcases hy with rfl|rfl
    · refine ⟨rfl,hon.1,hon.2.1,by omega,?_⟩
      rcases hq with e|e
      · simp at e
      · rw [downOne,abs_le] at e; unfold Far; omega
    · have hne : q≠x := by unfold Far at gap; omega
      rcases hq with e|e
      · simp [Prod.ext_iff] at e; omega
      · exact False.elim (e (rowAtk k q x hne hr))
  · rintro ⟨rfl,hx,hxn,hstep,hfar⟩
    refine ⟨?_,?_,by simp [Prod.ext_iff]; omega,by simp [KAdj,Prod.ext_iff,abs_le]; omega,Or.inr ?_⟩
    · simp [OnBoard]; omega
    · simp [KAdj,Prod.ext_iff,abs_le]; omega
    · rw [downOne,abs_le]; unfold Far at hfar; omega

/-- A protected queen directly above the bare king mates; no checkmate lookup. -/
theorem head_no_reply (n : ℕ) (k b : ℤ) (cover : |k-b|≤1) :
    Attacked (k,2) (b,1) (b,0) ∧ ∀ t, ¬ BMove n (k,2) (b,1) (b,0) t := by
  constructor
  · apply (downOne ..).2; simp
  · rintro ⟨x,y⟩ ⟨hon,ha,_,hk,hq⟩
    simp [OnBoard] at hon
    simp [KAdj,Prod.ext_iff,abs_le] at ha
    have hy : y=0 ∨ y=1 := by omega
    rcases hy with rfl|rfl
    · rcases hq with e|h
      · simp at e
      · apply h; rw [downOne,abs_le]; omega
    · by_cases e : x=b
      · subst x; apply hk; simp [KAdj,abs_le]; simp [abs_le] at cover; omega
      · rcases hq with h|h
        · simp [e] at h
        · exact h (rowAtk k b x (Ne.symm e) (by decide))

end OMA.S_oeis_a225551.Rail

namespace OMA.S_oeis_a225551.KnightRun
abbrev Sq := ℤ × ℤ
private theorem raiseOne {n k : ℕ} {w q b : Sq} (h : Win n k w q b) : Win n (k+1) w q b := by
  induction k generalizing w q b with
  | zero => exact False.elim h
  | succ k ih =>
    obtain ⟨w',q',legal,live,all⟩ := h
    exact ⟨w',q',legal,live,fun s m => ⟨(all s m).1,ih (all s m).2⟩⟩

private theorem raiseTo {n k l : ℕ} {w q b : Sq} (h : Win n k w q b) (le : k≤l) :
    Win n l w q b := by
  induction le with
  | refl => exact h
  | step _ ih => exact raiseOne ih

theorem alive {n : ℕ} {v b : ℤ} (hv : 3≤v ∧ v<n) (hb : 0≤b ∧ b+2≤v) :
    ∃ f, Rail.Escape n b v f := by
  by_cases p : b=0
  · exact ⟨b+1,by unfold Rail.Escape Rail.Far;omega⟩
  · exact ⟨b-1,by unfold Rail.Escape Rail.Far;omega⟩

theorem in_left {n : ℕ} {v b f : ℤ} (hb : b+2≤v) (hf : Rail.Escape n b v f) :
    0≤f ∧ f+2≤v := by unfold Rail.Escape Rail.Far at hf; omega

/-- Chase along rank 3 (zero based). If the black king runs away to file zero,
every paid king step removes a file from the remaining pursuit budget. -/
private theorem swapAdj (p q : Sq) : KAdj p.swap q.swap ↔ KAdj p q := by
  simp [KAdj, Prod.ext_iff, abs_le]; omega

private theorem swapRay {f : Sq → Prop} {q b : Sq} (h : Slide f q b) :
    Slide (fun z => f z.swap) q.swap b.swap := by
  obtain ⟨v,hv,k,hk,he,free⟩ := h
  have dir : v.swap ∈ dirs := by
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hv ⊢
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine ⟨v.swap,dir,k,hk,congrArg Prod.swap he,?_⟩
  exact free

private theorem swapWhite {n : ℕ} {w q b w' q' : Sq} (h : WMove n w q b w' q') :
    WMove n w.swap q.swap b.swap w'.swap q'.swap := by
  rcases h with ⟨rfl,on,st,x,y,z⟩|⟨rfl,on,x,y,slide⟩
  · left; exact ⟨rfl,⟨on.2.2.1,on.2.2.2,on.1,on.2.1⟩,(swapAdj ..).2 st,
      fun e => x (congrArg Prod.swap e),fun e => y (congrArg Prod.swap e),fun e => z ((swapAdj ..).1 e)⟩
  · right; refine ⟨rfl,⟨on.2.2.1,on.2.2.2,on.1,on.2.1⟩,fun e => x (congrArg Prod.swap e),
      fun e => y (congrArg Prod.swap e),?_⟩
    change Slide _ _ _ at slide ⊢
    simpa [Prod.ext_iff,and_comm] using swapRay slide

private theorem swapAttack {w q b : Sq} (h : Attacked w q b) : Attacked w.swap q.swap b.swap := by
  unfold Attacked Reach at h ⊢
  simpa [Prod.ext_iff,and_comm] using swapRay h

private theorem swapBlack {n : ℕ} {w q b z : Sq} (h : BMove n w q b z) :
    BMove n w.swap q.swap b.swap z.swap := by
  obtain ⟨on,adj,x,y,esc⟩ := h
  refine ⟨⟨on.2.2.1,on.2.2.2,on.1,on.2.1⟩,(swapAdj ..).2 adj,
    fun e => x (congrArg Prod.swap e),fun e => y ((swapAdj ..).1 e),?_⟩
  exact esc.imp (congrArg Prod.swap) (fun h e => h (swapAttack e))

theorem swapWin {n k : ℕ} {w q b : Sq} (h : Win n k w q b) : Win n k w.swap q.swap b.swap := by
  induction k generalizing w q b with
  | zero => exact False.elim h
  | succ k ih =>
    obtain ⟨u,v,legal,live,all⟩ := h
    refine ⟨u.swap,v.swap,swapWhite legal,?_,?_⟩
    · exact live.imp swapAttack (fun ⟨z,hz⟩ => ⟨z.swap,swapBlack hz⟩)
    · intro z hm
      obtain ⟨nc,hw⟩ := all z.swap (swapBlack hm)
      exact ⟨fun e => nc (congrArg Prod.swap e),ih hw⟩

theorem liftBudget {n k l : ℕ} {w q b : Sq} (h : Win n k w q b) (le : k≤l) :
    Win n l w q b := raiseTo h le
end OMA.S_oeis_a225551.KnightRun


namespace OMA.S_oeis_a225551.EdgeBridge
abbrev Sq := ℤ × ℤ
def tr (a : ℤ) (p : Sq) : Sq := (a+p.1,p.2)
def along (q d : Sq) (k : ℕ) : Sq := (q.1 + (k:ℤ)*d.1, q.2 + (k:ℤ)*d.2)
@[simp] theorem tr_eq {a : ℤ} {p q : Sq} : tr a p = tr a q ↔ p=q := by
  simp [tr, Prod.ext_iff]
theorem tr_ray (a : ℤ) (q d : Sq) (k : ℕ) :
    along (tr a q) d k = tr a (along q d k) := by simp [along,tr,add_assoc]

def bound (q s : Sq) : ℕ := (s.1-q.1).toNat+(q.1-s.1).toNat+(s.2-q.2).toNat+(q.2-s.2).toNat
theorem bound_ok {d q s : Sq} {k : ℕ} (hd : d ∈ dirs) (h : s = along q d k) : k ≤ bound q s := by
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  subst s
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bound,along]

def ray (blk : Sq → Bool) (q s : Sq) : Bool :=
  dirs.any fun d => (List.range (bound q s + 1)).any fun k =>
    decide (1 ≤ k ∧ s = along q d k) &&
    (List.range k).all fun j => decide (j=0) || !(blk (along q d j))
theorem ray_iff {a : ℤ} {f : Sq → Prop} {blk : Sq → Bool} {q s : Sq}
    (hf : ∀ p, f (tr a p) ↔ blk p = true) :
    ray blk q s = true ↔ Slide f (tr a q) (tr a s) := by
  simp only [ray,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨d,hd,k,_,⟨hk,he⟩,hh⟩
    refine ⟨d,hd,k,hk,?_,?_⟩
    · change tr a s = along (tr a q) d k
      rw [tr_ray,he]
    · intro j hj hjk
      change ¬f (along (tr a q) d j)
      rw [tr_ray,hf]
      rcases hh j hjk with h|h <;> simp_all
  · rintro ⟨d,hd,k,hk,he,hh⟩
    change tr a s = along (tr a q) d k at he
    rw [tr_ray,tr_eq] at he
    refine ⟨d,hd,k,by have := bound_ok hd he; omega,⟨hk,he⟩,?_⟩
    intro j hjk
    by_cases hj : j=0
    · exact Or.inl hj
    · have h := hh j (by omega) hjk
      change ¬f (along (tr a q) d j) at h
      rw [tr_ray,hf] at h
      exact Or.inr (by simpa using h)

def atk (w q s : Sq) := ray (fun t => decide (t=w)) q s
theorem atk_ok {a : ℤ} {w q s : Sq} : atk w q s = true ↔ Attacked (tr a w) (tr a q) (tr a s) :=
  by unfold atk Attacked Reach; apply ray_iff; intro p; simp
def travel (w b q s : Sq) := ray (fun t => decide (t=w ∨ t=b)) q s
theorem travel_ok {a : ℤ} {w b q s : Sq} :
    travel w b q s = true ↔ Reach (fun t => t=tr a w ∨ t=tr a b) (tr a q) (tr a s) :=
  ray_iff (fun p => by simp)

def near (p q : Sq) := decide (p≠q ∧ |p.1-q.1|≤1 ∧ |p.2-q.2|≤1)
theorem near_ok {a : ℤ} {p q : Sq} : near p q = true ↔ KAdj (tr a p) (tr a q) := by
  simp [near,KAdj,tr,Prod.ext_iff,abs_le]; omega
def neighbors (p : Sq) : List Sq := dirs.map (fun d => (p.1+d.1,p.2+d.2))
theorem neighbor_ok {p u : Sq} : u ∈ neighbors p ↔ near p u = true := by
  simp [neighbors,dirs,near,Prod.ext_iff,abs_le]; omega

def After (n k : ℕ) (w q b : Sq) : Prop :=
  (Attacked w q b ∨ ∃ t, BMove n w q b t) ∧ ∀ t, BMove n w q b t → t≠q ∧ Win n k w q t

theorem unshift (a : ℤ) (t : Sq) : ∃ u, t=tr a u :=
  ⟨(t.1-a,t.2),by simp [tr]⟩

end OMA.S_oeis_a225551.EdgeBridge


namespace OMA.S_oeis_a225551.StraightTurn
open EdgeBridge (tr tr_eq near near_ok atk atk_ok travel travel_ok neighbors neighbor_ok unshift After)
abbrev Point := ℤ × ℤ

structure Window where
  lo : ℤ
  hi : ℤ
  top : ℤ
  leftWall : Bool

def Fits (n : ℕ) (a : ℤ) (v : Window) : Prop :=
  0 ≤ a+v.lo ∧ a+v.hi<n ∧ v.top<n ∧ (v.leftWall=true → a+v.lo=0)

def inside (v : Window) (p : Point) := decide (v.lo ≤ p.1 ∧ p.1 ≤ v.hi ∧ 0 ≤ p.2 ∧ p.2 ≤ v.top)
def guarded (v : Window) (b : Point) := decide ((v.leftWall=true ∨ v.lo<b.1) ∧ b.1<v.hi ∧ b.2<v.top)
def whiteOK (v : Window) (w q b u t : Point) : Bool :=
  (decide (t=q) && inside v u && near w u && decide (u≠q ∧ u≠b) && !near u b) ||
  (decide (u=w) && inside v t && decide (t≠w ∧ t≠b) && travel w b q t)
def allowed (v : Window) (w q b : Point) : List Point :=
  (neighbors b).filter fun z => inside v z && decide (z≠w) && !near z w && (decide (z=q) || !atk w q z)

theorem on_of {n a v p} (h : Fits n a v) (hp : inside v p=true) : OnBoard n (tr a p) := by
  simp [inside,Fits,OnBoard,tr] at *;omega

theorem white_of {n a v w q b u t} (h : Fits n a v) (m : whiteOK v w q b u t=true) :
    WMove n (tr a w) (tr a q) (tr a b) (tr a u) (tr a t) := by
  simp only [whiteOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at m
  simp only [WMove,ne_eq,tr_eq,← near_ok,← travel_ok]
  rcases m with ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩|⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
  · exact Or.inl ⟨h1,on_of h h2,h3,h4.1,h4.2,by simp [h5]⟩
  · exact Or.inr ⟨h1,on_of h h2,h3.1,h3.2,h4⟩

theorem replies_iff {n a v w q b z} (h : Fits n a v) (gb : guarded v b=true) :
    z ∈ allowed v w q b ↔ BMove n (tr a w) (tr a q) (tr a b) (tr a z) := by
  simp only [allowed,List.mem_filter,neighbor_ok,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,Bool.not_eq_true',BMove,ne_eq,tr_eq,← near_ok,← atk_ok]
  constructor
  · rintro ⟨st,⟨⟨⟨hz,hw⟩,adj⟩,safe⟩⟩
    exact ⟨on_of h hz,st,hw,by simpa using adj,by simpa using safe⟩
  · rintro ⟨on,st,hw,adj,safe⟩
    refine ⟨st,⟨⟨⟨?_,hw⟩,by simpa using adj⟩,by simpa using safe⟩⟩
    simp [Fits] at h; simp [guarded] at gb
    simp [EdgeBridge.near,abs_le] at st
    simp [OnBoard,EdgeBridge.tr] at on
    simp [inside];rcases gb.1 with closed|off
    · have := h.2.2.2 closed;omega
    · omega

inductive Plan where
  | move (w q : Point) (kids : List (Point × Plan)) : Plan

def afterOK (v : Window) : ℕ → Point → Point → Point → List (Point × Plan) → Bool
  | 0,w,q,b,_ => guarded v b && atk w q b && (allowed v w q b).isEmpty
  | k+1,w,q,b,kids =>
    let rs := allowed v w q b
    guarded v b && (atk w q b || !rs.isEmpty) && rs.all fun z =>
      decide (z≠q) && kids.any fun (p,.move u t ks) =>
        decide (p=z) && whiteOK v w q z u t && afterOK v k u t z ks

theorem after_sound {n a v} (frame : Fits n a v) (k : ℕ) : ∀ w q b kids,
    afterOK v k w q b kids = true → After n k (tr a w) (tr a q) (tr a b) := by
  induction k with
  | zero =>
    intro w q b kids h
    simp only [afterOK,Bool.and_eq_true,List.isEmpty_iff] at h
    obtain ⟨⟨gb,ch⟩,rs⟩ := h
    refine ⟨Or.inl (atk_ok.mp ch),?_⟩
    intro t ht
    obtain ⟨z,rfl⟩ := unshift a t
    have := (replies_iff frame gb).2 ht
    simp [rs] at this
  | succ k ih =>
    intro w q b kids h
    simp only [afterOK,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨gb,live⟩,branches⟩ := h
    refine ⟨?_,?_⟩
    · rcases live with atk0|alive
      · exact Or.inl (atk_ok.mp atk0)
      · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ (by simpa using alive : allowed v w q b ≠ [])
        exact Or.inr ⟨tr a z,(replies_iff frame gb).1 hz⟩
    · intro t ht
      obtain ⟨z,rfl⟩ := unshift a t
      obtain ⟨notq,branch⟩ := branches z ((replies_iff frame gb).2 ht)
      rw [List.any_eq_true] at branch
      obtain ⟨⟨p,plan⟩,_,ok⟩ := branch
      obtain ⟨u,t,ks⟩ := plan
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ⟨by simpa using notq,u |> tr a,t |> tr a,white_of frame ok.1.2,ih u t z ks ok.2⟩

theorem beginPlan {n k : ℕ} {a : ℤ} {v : Window} {w q b u t : Point}
    (fit : Fits n a v) (ok : whiteOK v w q b u t=true) (kids : List (Point × Plan))
    (checked : afterOK v k u t b kids=true) :
    Win n (k+1) (tr a w) (tr a q) (tr a b) :=
  ⟨_,_,white_of fit ok,after_sound fit k u t b kids checked⟩
end OMA.S_oeis_a225551.StraightTurn

namespace OMA.S_oeis_a225551.OffsetBands
open StraightTurn
open EdgeBridge (tr)
def Chain (n k : ℕ) (w q : Point) : List Point → Prop
  | [] => True
  | z::zs => Win n k (tr 0 w) (tr 0 q) (tr 0 z) ∧ Chain n k w q zs

theorem member {n k w q zs} (all : Chain n k w q zs) {z} (mem : z∈zs) :
    Win n k (tr 0 w) (tr 0 q) (tr 0 z) := by
  induction zs with
  | nil => simp at mem
  | cons a as ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · exact all.1
    · exact ih all.2 later

end OMA.S_oeis_a225551.OffsetBands

namespace OMA.S_oeis_a225551.Shared
open KnightRun
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false

-- Re-elaborate the existing CentreGeometry ray lemmas against FinishRules.
def DefenseLine (q s : ℤ × ℤ) : Prop :=
  q.1 = s.1 ∨ q.2 = s.2 ∨ q.1 - q.2 = s.1 - s.2 ∨ q.1 + q.2 = s.1 + s.2

private theorem defense_line_of_slide {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ}
    (h : Slide blk q s) : DefenseLine q s := by
  rcases h with ⟨d, hd, k, _, rfl, _⟩
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [DefenseLine] <;> omega

private theorem defense_safe {wk q b : ℤ × ℤ} (h : ¬ DefenseLine q b) :
    ¬ Attacked wk q b :=
  fun hc => h (defense_line_of_slide (blk := fun x => x = wk) hc)

private theorem defense_attack_box_aux {wk q s d : ℤ × ℤ} {k : ℕ}
    (hd : d ∈ dirs) (hk : 1  ≤  k)
    (he : s = (q.1 + (k : ℤ) * d.1, q.2 + (k : ℤ) * d.2))
    (hOutside : (q.1 < wk.1 ∧ s.1 < wk.1) ∨ (q.2 < wk.2 ∧ s.2 < wk.2)) :
    Attacked wk q s := by
  refine ⟨d, hd, k, hk, he, ?_⟩
  intro j _ hj hh
  have hx := congrArg Prod.fst hh
  have hy := congrArg Prod.snd hh
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  subst s
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp at hx hy hOutside <;> omega

theorem defense_attack_box {wk q s : ℤ × ℤ} (hLine : DefenseLine q s)
    (hDist : s ≠ q)
    (hOutside : (q.1 < wk.1 ∧ s.1 < wk.1) ∨ (q.2 < wk.2 ∧ s.2 < wk.2)) :
    Attacked wk q s := by
  have hne : q.1 ≠ s.1 ∨ q.2 ≠ s.2 := by
    apply Classical.byContradiction
    intro h
    exact hDist (Prod.ext (by omega) (by omega))
  rcases hLine with hx | hy | hd | hd
  · by_cases h : q.2 < s.2
    · refine defense_attack_box_aux (d := (0, 1)) (k := (s.2 - q.2).toNat)
          (by decide) (by omega) ?_ hOutside
      apply Prod.ext <;> dsimp <;> omega
    · refine defense_attack_box_aux (d := (0, -1)) (k := (q.2 - s.2).toNat)
          (by decide) (by omega) ?_ hOutside
      apply Prod.ext <;> dsimp <;> omega
  · by_cases h : q.1 < s.1
    · refine defense_attack_box_aux (d := (1, 0)) (k := (s.1 - q.1).toNat)
          (by decide) (by omega) ?_ hOutside
      apply Prod.ext <;> dsimp <;> omega
    · refine defense_attack_box_aux (d := (-1, 0)) (k := (q.1 - s.1).toNat)
          (by decide) (by omega) ?_ hOutside
      apply Prod.ext <;> dsimp <;> omega
  · by_cases h : q.1 < s.1
    · refine defense_attack_box_aux (d := (1, 1)) (k := (s.1 - q.1).toNat)
          (by decide) (by omega) ?_ hOutside
      apply Prod.ext <;> dsimp <;> omega
    · refine defense_attack_box_aux (d := (-1, -1)) (k := (q.1 - s.1).toNat)
          (by decide) (by omega) ?_ hOutside
      apply Prod.ext <;> dsimp <;> omega
  · by_cases h : q.1 < s.1
    · refine defense_attack_box_aux (d := (1, -1)) (k := (s.1 - q.1).toNat)
          (by decide) (by omega) ?_ hOutside
      apply Prod.ext <;> dsimp <;> omega
    · refine defense_attack_box_aux (d := (-1, 1)) (k := (q.1 - s.1).toNat)
          (by decide) (by omega) ?_ hOutside
      apply Prod.ext <;> dsimp <;> omega

theorem centre_not_attacked {w q b : ℤ × ℤ} (h : ¬ DefenseLine q b) : ¬ Attacked w q b :=
  defense_safe h

theorem centre_attack_leftBelow {w q s : ℤ × ℤ} (h : DefenseLine q s) (hne : s ≠ q)
    (hW : (w.1 < q.1 ∧ w.1 < s.1) ∨ (w.2 < q.2 ∧ w.2 < s.2)) : Attacked w q s := by
  let phantom : ℤ × ℤ := (max q.1 s.1+1,0)
  have ha : Attacked phantom q s := defense_attack_box h hne (Or.inl (by dsimp [phantom]; omega))
  obtain ⟨d,hd,k,hk,eqn,_⟩ := ha
  refine ⟨d,hd,k,hk,eqn,?_⟩
  intro j _ hj hh
  have hx := congrArg Prod.fst hh
  have hy := congrArg Prod.snd hh
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  subst s
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp at hx hy hW <;> omega

end OMA.S_oeis_a225551.Shared

namespace OMA.S_oeis_a225551.DeepArrival.FileMirror
abbrev Point := ℤ × ℤ
def rot (n : ℕ) (p : Point) : Point := ((n:ℤ)-1-p.1,p.2)
@[simp] theorem twice (n : ℕ) (p : Point) : rot n (rot n p)=p := by ext <;> simp [rot]
@[simp] theorem rotEq {n : ℕ} {p q : Point} : rot n p = rot n q ↔ p=q :=
  ⟨fun h => by simpa using congrArg (rot n) h,congrArg _⟩
@[simp] theorem board {n : ℕ} {p : Point} : OnBoard n (rot n p) ↔ OnBoard n p := by simp [OnBoard,rot];omega
@[simp] theorem adj {n : ℕ} {p q : Point} : KAdj (rot n p) (rot n q) ↔ KAdj p q := by
  change (rot n p ≠ rot n q ∧ _ ∧ _) ↔ (p ≠ q ∧ _ ∧ _)
  rw [show (rot n p ≠ rot n q) ↔ p ≠ q from not_congr rotEq]
  apply and_congr_right
  intro _
  simp only [rot,abs_le];omega
private theorem ray (n : ℕ) {blk : Point → Prop} {a b : Point} (h : Slide blk a b) :
    Slide (fun p => blk (rot n p)) (rot n a) (rot n b) := by
  obtain ⟨d,hd,k,hk,rfl,free⟩ := h
  have dir : (-d.1,d.2) ∈ dirs := by
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine ⟨_,dir,k,hk,?_,?_⟩
  · ext <;> (simp [rot, mul_neg] <;> omega)
  · intro j lo hi
    convert free j lo hi using 2; ext <;> (simp [rot, mul_neg] <;> omega)
private theorem inverseEq {n : ℕ} {p q : Point} : rot n p=q ↔ p=rot n q := by
  constructor <;> intro h <;> simpa using congrArg (rot n) h
theorem attack {n : ℕ} {w q b : Point} (h : Attacked w q b) : Attacked (rot n w) (rot n q) (rot n b) := by
  simpa only [Attacked,Reach,inverseEq] using ray n (blk:=fun t => t=w) (a:=q) (b:=b) h
theorem white {n : ℕ} {w q b W Q : Point} (h : WMove n w q b W Q) :
    WMove n (rot n w) (rot n q) (rot n b) (rot n W) (rot n Q) := by
  simp only [WMove,rotEq,board,adj,ne_eq] at *
  rcases h with king|⟨eq,on,ne,nb,sl⟩
  · exact Or.inl king
  · exact Or.inr ⟨eq,on,ne,nb,by simpa only [Reach,inverseEq] using ray n sl⟩
theorem black {n : ℕ} {w q b z : Point} (h : BMove n w q b z) :
    BMove n (rot n w) (rot n q) (rot n b) (rot n z) := by
  simp only [BMove,board,adj,ne_eq,rotEq] at *
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.imp id (fun no yes => no (by simpa using attack (n:=n) yes))⟩
theorem rotateWin {n k : ℕ} {w q b : Point} (h : Win n k w q b) :
    Win n k (rot n w) (rot n q) (rot n b) := by
  induction k generalizing w q b with
  | zero => exact False.elim h
  | succ k ih =>
    obtain ⟨W,Q,legal,live,all⟩ := h
    refine ⟨_,_,white legal,live.imp attack (fun ⟨z,hz⟩ => ⟨_,black hz⟩),?_⟩
    intro z move
    obtain ⟨nc,win⟩ := all (rot n z) (by simpa using black move)
    exact ⟨fun eq => nc (by simpa using congrArg (rot n) eq),by simpa using ih win⟩
end OMA.S_oeis_a225551.DeepArrival.FileMirror

namespace OMA.S_oeis_a225551.EvenWindow
open KnightRun Shared
set_option linter.unnecessarySeqFocus false

def Band (r f y : ℤ) := 2≤f ∧ 0≤y ∧ y<r ∧ f-1≠r-y

/-- East distance is the first coordinate; the opposing king is west of file 1. -/
theorem trackReplies {n : ℕ} {h r f y i j : ℤ} (geo : 3≤r ∧ r<n ∧ h<n ∧ f+4≤h)
    (band : Band r f y) :
    BMove n (h-1,2) (1,r) (f,y) (i,j) ↔ KAdj (f,y) (i,j) ∧ Band r i j := by
  unfold Band at *
  constructor
  · rintro ⟨on,adj,_,_,safe⟩
    have delta:=adj
    simp [KAdj,Prod.ext_iff,abs_le] at delta
    have ne : (i,j)≠(1,r) := by simp [Prod.ext_iff];omega
    have miss : ¬ DefenseLine (1,r) (i,j) := fun line =>
      (safe.resolve_left ne) (defense_attack_box line ne (Or.inl (by dsimp;omega)))
    simp [DefenseLine] at miss
    simp [OnBoard] at on
    exact ⟨adj,by omega⟩
  · rintro ⟨adj,p⟩
    have delta:=adj
    simp [KAdj,Prod.ext_iff,abs_le] at delta
    exact ⟨by simp [OnBoard];omega,adj,by simp [Prod.ext_iff];omega,
      by simp [KAdj,abs_le,Prod.ext_iff];omega, Or.inr (centre_not_attacked (by simp [DefenseLine];omega))⟩

theorem trackLive {r f y : ℤ} (rank : 3≤r) (band : Band r f y) :
    ∃ i j, KAdj (f,y) (i,j) ∧ Band r i j := by
  unfold Band at *
  by_cases diag : f=r-y
  · let j:=if y=0 then 1 else y-1
    refine ⟨f+1,j,?_,?_⟩ <;> dsimp [j] <;> split_ifs <;>
      simp [KAdj,abs_le,Prod.ext_iff] <;> omega
  · exact ⟨f+1,y,by simp [KAdj,Prod.ext_iff,abs_le],by omega⟩

end OMA.S_oeis_a225551.EvenWindow

namespace OMA.S_oeis_a225551.SouthTurn
open KnightRun
def Replies (u v : ℤ) (z : Sq) :=
  z=(u-3,v-2) ∨ z=(u-1,v-2) ∨ z=(u-3,v-1)

end OMA.S_oeis_a225551.SouthTurn

namespace OMA.S_oeis_a225551.CentralRail
open KnightRun
set_option linter.unnecessarySeqFocus false

/-- An edge rail with horizontal pursuit and height charged simultaneously.
Only the end toward which Black is ahead contributes a horizontal deadline. -/
theorem chase {n : ℕ} {v : ℤ} (room : 3 ≤ v ∧ v < n) (k : ℕ) (i h b : ℤ)
    (on : 0 ≤ i ∧ i < n ∧ 2 ≤ h ∧ h < n ∧ 0 ≤ b ∧ b+2 ≤ v)
    (height : h-1 ≤ k)
    (left : b+1 < i → i ≤ k) (right : i+1 < b → v-2-i ≤ k) :
    Win n k (i,h) (v,1) (b,0) := by
  induction k generalizing i h b with
  | zero =>  omega
  | succ k ih => 
    by_cases done_ : h=2 ∧ |i-b| ≤ 1
    · obtain ⟨rfl,lag⟩:=done_
      have mv : WMove n (i,2) (v,1) (b,0) (i,2) (b,1) := by
        right;exact ⟨rfl,by simp [OnBoard];omega,by simp,by simp,(-1,0),by decide,
          (v-b).toNat,by omega,by simp [Prod.ext_iff];omega,by intro j _ _;simp⟩
      have mate:=Rail.head_no_reply n i b lag
      exact ⟨_,_,mv,Or.inl mate.1, fun z e =>  (mate.2 z e).elim⟩
    let I := max (i-1) (min (i+1) b)
    let H := max 2 (h-1)
    have move : WMove n (i,h) (v,1) (b,0) (I,H) (v,1) := by
      left;refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;>  simp [I,H,OnBoard,KAdj,abs_le,Prod.ext_iff] at * <;>  omega
    have spec:=fun x y =>  Rail.rail_replies n I v b x y (r:=H) (Or.inl on.2.2.2.2.2) (by omega) (by dsimp [H];omega)
    obtain ⟨g,hg⟩:=alive room ⟨on.2.2.2.2.1,on.2.2.2.2.2⟩
    refine ⟨_,_,move,Or.inr ⟨(g,0),(spec _ _).2 ⟨rfl,hg⟩⟩,?_⟩
    rintro ⟨f,y⟩ m
    obtain ⟨rfl,hf⟩ := (spec _ _).1 m
    have interval:=in_left on.2.2.2.2.2 hf
    have step:=hf.2.2.1
    simp only [abs_le] at done_ ⊢
    exact ⟨by simp,ih I H f (by dsimp [I,H];omega) (by dsimp [H];omega)
      (by dsimp [I];omega) (by dsimp [I];omega)⟩

/-- Black is already on the true edge. The queen moves diagonally from
height three to the rail before the pursuit clock starts. -/
theorem edgeSeal {n k : ℕ} (i h c b : ℤ) (space : 1 ≤ c ∧ c+2 < n ∧ 0 ≤ b ∧ b ≤ c ∧ 3 ≤ h ∧ h < n ∧ 0 ≤ i ∧ i < n)
    (bank : h-1 ≤ k ∧ i ≤ k ∧ c-i ≤ k) :
    Win n (k+1) (i,h) (c,3) (b,0) := by
  have mv : WMove n (i,h) (c,3) (b,0) (i,h) (c+2,1) := by
    right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp,
      (1,-1),by decide,2,by decide,by simp,?_⟩
    intro j hj hj';have : j=1 := by omega
    subst j;simp [Prod.ext_iff];omega
  have spec:=fun x y =>  Rail.rail_replies n i (c+2) b x y (r:=h) (Or.inl (by omega)) (by omega) (by omega)
  obtain ⟨f,hf⟩:=alive (n:=n) (v:=c+2) (by omega) (b:=b) (by omega)
  refine ⟨_,_,mv,Or.inr ⟨(f,0),(spec _ _).2 ⟨rfl,hf⟩⟩,?_⟩
  rintro ⟨g,y⟩ m
  obtain ⟨rfl,e⟩:=(spec _ _).1 m
  have bounds:=in_left (show b+2 ≤ c+2 by omega) e
  exact ⟨by simp,chase (v:=c+2) (by omega) k i h g (by omega) (by omega) (by omega) (by omega)⟩
#print axioms edgeSeal
end OMA.S_oeis_a225551.CentralRail

namespace OMA.S_oeis_a225551.EdgeDeadline
open KnightRun
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

/-- A prior queen line of any direction can be handed to the same true-edge
pursuit if the new queen move is legal on this board. -/
theorem landOnRail {n k : ℕ} {i h x v : ℤ} {q : Sq}
    (mv : WMove n (i,h) q (x,0) (i,h) (v,1))
    (geo : 0 ≤ i ∧ i<n ∧ 2 ≤ h ∧ h<n ∧ 3 ≤ v ∧ v<n ∧ 0 ≤ x ∧ x+2 ≤ v)
    (height : h-1 ≤ k) (horizontal : ∀ f, Rail.Escape n x v f →
      (f+1 < i → i ≤ k) ∧ (i+1 < f → v-2-i ≤ k)) :
    Win n (k+1) (i,h) q (x,0) := by
  have spec:=fun f g => Rail.rail_replies n i v x f g (r:=h)
    (Or.inl geo.2.2.2.2.2.2.2) (by omega) (by omega)
  obtain ⟨f,hf⟩:=alive (n:=n) (v:=v) (by omega) (by omega : 0≤x ∧ x+2≤v)
  refine ⟨_,_,mv,Or.inr ⟨(f,0),(spec _ _).2 ⟨rfl,hf⟩⟩,?_⟩
  rintro ⟨g,y⟩ bm
  obtain ⟨rfl,hg⟩:=(spec _ _).1 bm
  have interval:=in_left (show x+2 ≤ v by omega) hg
  have bank:=horizontal g hg
  exact ⟨by simp,CentralRail.chase (v:=v) (by omega) k i h g (by omega) height bank.1 bank.2⟩

/-- At the first touch of any real edge, turn it into rank zero by a board
symmetry. The king may be off the diagonal. Track only the end toward which
the actual post-seal reply is ahead of the supporting king. -/
theorem variableEdge {n k : ℕ} {i h u r x : ℤ}
    (geo : 0 ≤ i ∧ i<n ∧ 3 ≤ h ∧ h<n ∧ 2 ≤ u ∧ u+2<n ∧ 0 ≤ x ∧ x ≤ u-1)
    (row : r=2 ∨ r=3) (height : h-1 ≤ k)
    (horizontal : ∀ f, Rail.Escape n x (u+r-1) f →
      (f+1 < i → i ≤ k) ∧ (i+1 < f → u+r-3-i ≤ k)) :
    Win n (k+1) (i,h) (u,r) (x,0) := by
  have mv : WMove n (i,h) (u,r) (x,0) (i,h) (u+r-1,1) := by
    right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff] <;> omega,
      by simp [Prod.ext_iff],(1,-1),by decide,(r-1).toNat,by omega,?_,?_⟩
    · simp [Prod.ext_iff];omega
    · intro j hj hj';simp [Prod.ext_iff];omega
  exact landOnRail mv (by omega) height (by intro f ef;have z:=horizontal f ef;exact ⟨z.1,by intro p;have b:=z.2 p;omega⟩)

end OMA.S_oeis_a225551.EdgeDeadline
