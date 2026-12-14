import JXPick
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

set_option maxHeartbeats 950000

theorem plus_sub (b p : Pt) : plus b (sub p b)=p := by simp [plus]
theorem sub_plus (b p : Pt) : sub (plus b p) b = p := by simp [sub]
theorem sub_self (b : Pt) : sub b b=O := by simp [sub]
theorem sub_same {b x y : Pt} : sub x b = sub y b ↔ x=y := by simp [Prod.ext_iff,sub]
theorem sub_zero {b x : Pt} : sub x b = O ↔ x=b := by
  rw [←sub_self b,sub_same]

theorem translated {w q b v : Pt} :
    Attacked w q v ↔ Attacked (sub w b) (sub q b) (sub v b) := by
  constructor
  · rintro ⟨d,m,k,lo,eq,c⟩
    refine ⟨d,m,k,lo,by simp only [sub,Prod.ext_iff] at eq ⊢;omega,?_⟩
    intro j jl jh t
    apply c j jl jh
    simp only [sub,Prod.ext_iff] at t ⊢;omega
  · rintro ⟨d,m,k,lo,eq,c⟩
    refine ⟨d,m,k,lo,by simp only [sub,Prod.ext_iff] at eq ⊢;omega,?_⟩
    intro j jl jh t
    apply c j jl jh
    simp only [sub,Prod.ext_iff] at t ⊢;omega

theorem line_lift {w q b p : Pt}
    (g : Reach (fun r => r=sub w b ∨ r=O) (sub q b) (sub p b)) :
    Reach (fun r => r=w ∨ r=b) q p := by
  obtain ⟨d,m,k,lo,eq,c⟩ := g
  refine ⟨d,m,k,lo,by simp only [sub,Prod.ext_iff] at eq ⊢;omega,?_⟩
  intro j jl jh t
  apply c j jl jh
  simp only [sub,Prod.ext_iff,O] at t ⊢;omega

theorem fold_expanded {q p : Pt} (c : Compatible q p) :
    crop (expand q p) = p := by
  have small {x : ℤ} (h : mid x) : sat x=x := by unfold mid sat at *;omega
  have x : (crop q).1=p.1 ∨ mid p.1 := by unfold Compatible Box mid at *;tauto
  have y : (crop q).2=p.2 ∨ mid p.2 := by unfold Compatible Box mid at *;tauto
  apply Prod.ext
  · change sat (if (crop q).1=p.1 then q.1 else p.1) = p.1
    by_cases h : (crop q).1=p.1
    · rw [if_pos h];exact h
    · rw [if_neg h];exact small (x.resolve_left h)
  · change sat (if (crop q).2=p.2 then q.2 else p.2) = p.2
    by_cases h : (crop q).2=p.2
    · rw [if_pos h];exact h
    · rw [if_neg h];exact small (y.resolve_left h)

theorem strict_enter {n : ℕ} {w q b : Pt} (st : Start n w q b) (bw : Box 5 (sub w b)) :
    pick strict (sub w b) (crop (sub q b)) := by
  refine strict_ok bw ?_ (sub_same.not.mpr st.2.2.2.1) (sub_zero.not.mpr st.2.2.2.2.1) ?_
  · have f := KCentral.farStart st
    simp only [Far,sub] at *;omega
  · intro h
    apply st.2.2.2.2.2.2.2;apply (translated (b:=b)).mpr
    rw [sub_self];exact h

theorem moved_far {b u : Pt} (f : Far (sub u b) O) :
    u ≠ b ∧ ¬ KAdj u b := by
  simp only [Far,KAdj,abs_le,ne_eq,Prod.ext_iff] at *;omega

def Room (n : ℕ) (b p : Pt) : Prop :=
  (mid p.1 → 0≤b.1+p.1 ∧ b.1+p.1<n) ∧ (mid p.2 → 0≤b.2+p.2 ∧ b.2+p.2<n)

def Allowed (n : ℕ) (b : Pt) (m : ℕ) : Prop :=
  ∀ u p, Padded u p → pick m u p → pick postMask u p ∧
    OnBoard n (plus b u) ∧ Room n b p

theorem allowed_trim {n b a} (f : Allowed n b a) : Trim a :=
  fun _ _ pd hit => post_trim _ _ pd (f _ _ pd hit).1

theorem expand_inside {n : ℕ} {b q p : Pt}
    (src : OnBoard n q) (dest : Room n b p) (c : Compatible (sub q b) p) :
    OnBoard n (plus b (expand (sub q b) p)) := by
  simp only [OnBoard,expand,sub,Room,Compatible,Box,mid] at src dest c ⊢
  split_ifs <;> omega

def LocalBit (m : ℕ) (w q b : Pt) := pick m (sub w b) (crop (sub q b))

theorem previous_ok {n a : ℕ} {w q b : Pt} (st : Start n w q b) (fit : Allowed n b a)
    (bw : Box 5 (sub w b)) (hit : LocalBit (previous a) w q b) :
    ∃ u p, WMove n w q b u p ∧ Box 5 (sub u b) ∧ LocalBit a u p b := by
  have on : Pairs (sub w b) (crop (sub q b)) := ⟨five_six bw,crop_in _⟩
  have trim := allowed_trim fit
  rcases pOr.mp (pAnd.mp hit).2 with king|queen
  · obtain ⟨u,adj,h⟩ := hop_ok on king
    have pd : Padded u (crop (sub q b)) := by
      have r := on.2
      simp only [KAdj,abs_le,Padded,Box] at adj bw r ⊢
      omega
    obtain ⟨p,ou,_⟩ := fit _ _ pd h
    obtain ⟨bu,_,ne,_,f⟩ := (post_ok pd).mp p
    have sep := moved_far (u:=plus b u) (b:=b) (by rwa [sub_plus])
    refine ⟨plus b u,q,.inl ⟨rfl,ou,?_,?_,sep⟩,by rwa [sub_plus],?_⟩
    · simp only [KAdj,abs_le,ne_eq,Prod.ext_iff,plus,sub] at adj ⊢;omega
    · intro e
      have eq := congrArg (fun x=>sub x b) e
      rw [sub_plus] at eq
      exact ne ((crop_near bu).mpr eq.symm).symm
    · unfold LocalBit;rw [sub_plus];exact h
  obtain ⟨p,bp,c,h,r⟩ := direct_ok on trim queen
  have pd := pad_of (show Pairs (sub w b) p from ⟨on.1,bp⟩)
  obtain ⟨post,_,op⟩ := fit _ _ pd h
  obtain ⟨_,_,ne,away,_⟩ := (post_ok pd).mp post
  let v := plus b (expand (sub q b) p)
  have eq : crop (sub v b)=p := by rw [sub_plus];exact fold_expanded c
  refine ⟨w,v,.inr ⟨rfl,expand_inside st.2.1 op c,?_,?_,?_⟩,bw,?_⟩
  · intro z
    apply ne
    rw [←eq,z,shrink bw]
  · intro z
    apply away
    rw [←eq,z,sub_self,shrink (by simp [Box])]
  · apply line_lift;rw [sub_plus];exact crop_reach bw bp c r
  · unfold LocalBit;rw [eq];exact h

#print axioms strict_enter
#print axioms previous_ok
end KQKLab.Push
