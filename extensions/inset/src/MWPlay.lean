import MWDistance
import MWLocal
import MWBridgeSpec

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt sm Far depth placed nextStart black)
open KQKLab.Cold (Safe Pair InCold)
open KQKLab.Local
namespace KQKLab.Play
set_option maxHeartbeats 450000

def sum (s : ℕ) (w b : Pt) : Pt := (w.1+b.1-2*s,w.2+b.2-2*s)
def At (G : Policy) (s : ℕ) (h : ℤ) (w q b : Pt) :=
  ¬DefenseLine q b ∧ G h (sum s w b) (sub w b) (sub q b)

theorem queenLine {w q b Q : Pt} (mv : Reach (fun r => r=w ∨ r=b) q Q) :
    DefenseLine q Q := by
  obtain ⟨a,dir,k,pos,eq,path⟩ := mv
  exact KCentral.ray (w:=w) ⟨a,dir,k,pos,eq,fun j l h d => path j l h (.inl d)⟩

theorem transport {G : Policy} {n s : ℕ} {h : ℤ} {w q b : Pt}
    (room : depth n 1 b) (choice : Escape G h (sum s w b) (sub w b) (sub q b)) :
    ∃ v, BMove n w q b v ∧ (v=q ∨ At G s h w q v) := by
  obtain ⟨d,adj,far,good⟩ := choice
  let v := plus b d
  have o : OnBoard n v := by
    simp [depth,KAdj,abs_le,O] at room adj
    simp [v,OnBoard];omega
  have a : KAdj b v := by simp [O,KAdj,abs_le,Prod.ext_iff,v,plus] at adj ⊢;omega
  have f : Far w v := by simp [Far,v] at far ⊢;omega
  rcases good with eat|⟨safe,g⟩
  · have e : v=q := by simp [v,plus,eat,sub]
    exact ⟨v,black o a f (.inl e),.inl e⟩
  · have e : ¬DefenseLine q v := by simp [DefenseLine,v] at safe ⊢;omega
    refine ⟨v,black o a f (.inr e),.inr ⟨e,?_⟩⟩
    convert g using 1 <;> simp [sub,v,plus,sum,Prod.ext_iff] <;> omega

theorem hotClock {G : Policy} (proof : Certified G)
    {n s k : ℕ} {w q b : Pt} {h : ℤ} (big : 9 ≤ n ∧ 2*s ≤ n ∧ n ≤ 2*s+1) (st : Start n w q b)
    (start : 3 ≤ h) (clock : h+k+2*(s:ℤ)+4=2*(n:ℤ)) (here : At G s h w q b) :
    ¬Win n k w q b := by
  induction k generalizing w q b h with
  | zero => exact id
  | succ k ih =>
    intro win
    have bd := st.2.2.1
    have limit := proof.1 _ _ _ _ here.2
    have sep := distanceClock (by omega) st win
    have inner : depth n 1 b := by
      simp only [max_le_iff,abs_le] at sep
      simp [depth,Box,sum,OnBoard] at limit bd ⊢
      omega
    obtain ⟨W,Q,mv,_,all⟩ := win
    obtain ⟨_,_,ne,nb,wide⟩ := placed st mv
    have next : Escape G (h+1) (sum s W b) (sub W b) (sub Q b) := by
      have eq : sum s W b = plus (sum s w b) (sub (sub W b) (sub w b)) := by
        simp [Prod.ext_iff,sum,plus];omega
      rw [eq]
      apply proof.2.2 h _ _ _ _ _ start here.2
      · have p := KCentral.farStart st; simp [Far] at p ⊢;omega
      · have p := here.1; simp [DefenseLine] at p ⊢;omega
      · have p := st.2.2.2.1; simp [Prod.ext_iff,sub] at p ⊢;omega
      · simp [Far] at wide ⊢;omega
      · simp [Prod.ext_iff,O,sub] at nb ⊢;omega
      · simp [Prod.ext_iff,sub] at ne ⊢;omega
      · rcases mv with km|qm
        · refine .inl ⟨?_,by rw [km.1]⟩
          have p := km.2.2.1; simp [KAdj,abs_le,sub,Prod.ext_iff] at p ⊢;omega
        · refine .inr ⟨by rw [qm.1],?_⟩
          have p := queenLine qm.2.2.2.2; simp [DefenseLine] at p ⊢;omega
    obtain ⟨u,legal,res⟩ := transport inner next
    obtain ⟨nc,good⟩ := all u legal
    exact ih (nextStart st mv legal nc) (by omega) (by omega) (res.resolve_left nc) good

theorem enter {G : Policy} (proof : Certified G)
    {n s m z : ℕ} {W q b : Pt} (big : 9 ≤ n ∧ 2*s ≤ n ∧ n ≤ 2*s+1)
    (safe : Safe n s z q b) (ray : ¬DefenseLine q b)
    (inner : depth n 1 b) (fine : Far W b) (ne : W≠q)
    (u1 : W.1≤(m:ℤ)) (u2 : W.2≤(m:ℤ))
    (low : 2*(s:ℤ)-1 ≤ sm W) (high : sm W ≤ 2*(s:ℤ)) :
    ∃ v, BMove n W q b v ∧ (v=q ∨ At G s ((m:ℤ)-s+z+3) W q v) := by
  let U : Pt := (W.1-s,W.2-s)
  let V : Pt := (b.1-s,b.2-s)
  have a : Crossing ((m:ℤ)-s) z U V (sub q b) := by
    obtain ⟨_,l,r,x,y,i,j,zero⟩ := safe
    unfold sm at l r low high
    unfold Crossing
    refine ⟨by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp [U];omega
    · simp [U];omega
    · simp [sm,U];omega
    · simp [sm,U];omega
    · simp [sm,V];omega
    · simp [sm,V];omega
    · simp [V];omega
    · simp [V];omega
    · simp [V];omega
    · simp [V];omega
    · intro hz
      obtain ⟨rfl,d⟩ := zero (by omega)
      simp [V,Prod.ext_iff] at d ⊢;omega
    · simp [Far,U,V] at fine ⊢;omega
    · simp [DefenseLine] at ray ⊢;omega
    · simp [Prod.ext_iff,sub,U,V] at ne ⊢;omega
  apply transport inner
  have s1 : plus U V=sum s W b := by simp [plus,U,V,sum,Prod.ext_iff];omega
  have s2 : sub U V=sub W b := by simp [sub,U,V]
  rw [←s1,←s2]
  exact proof.2.1 _ _ _ _ _ a

#print axioms hotClock
#print axioms enter
end KQKLab.Play
