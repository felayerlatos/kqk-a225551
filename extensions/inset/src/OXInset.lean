import MXUpper
import GXSummit

open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt sm)
open KQKLab.Push
open KQKLab.Crest (Camp Delay campFacts ramp checked bounds)
open KQKLab.Launch (phase rel)
open private KQKLab.Push.homeward from MXStart

namespace KQKLab.Inner

def Inset (n d : ℕ) (w : Pt) : Prop :=
  (d:ℤ)≤w.1 ∧ w.1<(n:ℤ)-d ∧ (d:ℤ)≤w.2 ∧ w.2<(n:ℤ)-d

/-- Each full layer inside the board saves one approach step. -/
theorem save {n d : ℕ} {w q b : Pt} (hn : 18≤n) (st : Start n w q b)
    (hw : Inset n d w) : Win n (2*n-3-n/2-d) w q b := by
  let L : ℤ := ((n-1)/2:ℕ)
  let e : ℤ := (n:ℤ)-1-2*L
  have ln : (n:ℤ)-1=2*L+e := by unfold e;omega
  have be : 0≤e ∧ e≤1 := by unfold e L;omega
  have plain : Plain n L := fun _ _ _ s pay => central hn ln be s pay
  have way : OnWay n L e := fun _ _ _ _ _ s pos left eq box pay =>
    approach2 hn ln be s pos left eq box pay
  have seat : OnSeat n L e := fun _ _ _ _ s pos choice box pay =>
    seat2 hn ln be s pos choice box pay
  unfold Inset at hw
  exact KQKLab.Push.homeward hn ln be plain (savings hn ln be) way seat _
    (L-d) w q b st (by omega) (by unfold L;omega)

/-- Start the delay argument after d diagonal king steps, with the black
king already in the seat prescribed by the phase at that time. -/
theorem lag {n d : ℕ} (hn : 16≤n) (lt : d<n/2) :
    ∃ q b, Start n (d,d) q b ∧ ¬Win n (2*n-4-n/2-d) (d,d) q b := by
  let s := n/2
  have big : 8≤s ∧ 2*s≤n ∧ n≤2*s+1 := by unfold s;omega
  have prior : d<s := lt
  let q := KQKLab.Launch.home s
  let b : Pt := ((s:ℤ)+1-phase s d,(s:ℤ)+1)
  have parity : phase s d=0 ∨ phase s d=1 := by unfold phase;omega
  have camp : Camp s d 0 q b := by
    refine .inl ⟨rfl,rfl,?_⟩
    rcases parity with even|odd
    · exact .inl ⟨even,by simp [b,rel,even]⟩
    · exact .inr (.inl ⟨odd,by simp [b,rel,odd]⟩)
  have st : Start n (d,d) q b := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,centre_not_attacked (campFacts big.1 camp).2⟩
    all_goals
      simp only [OnBoard,q,KQKLab.Launch.home,b,ne_eq,Prod.ext_iff,KAdj,abs_le]
      omega
  refine ⟨q,b,st,?_⟩
  have delay : Delay s d 0 (d,d) := by
    by_cases last : d+1=s
    · exact .inr ⟨rfl,last,by simp only [rel,KQKLab.Crest.diagonal,Prod.ext_iff];omega⟩
    · left;simp only [sm];omega
  exact ramp checked bounds big st delay le_rfl le_rfl (by unfold s;omega) (by decide) camp

#print axioms save
#print axioms lag
end KQKLab.Inner
