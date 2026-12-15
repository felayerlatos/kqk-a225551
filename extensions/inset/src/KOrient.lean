import KWindows
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
namespace KCentral

def sw (p : Pt) : Pt := (p.2,p.1)
@[simp] theorem swsw (p : Pt) : sw (sw p) = p := rfl

theorem swAdj {p r : Pt} (a : KAdj p r) : KAdj (sw p) (sw r) := by
  simp [sw,KAdj,Prod.ext_iff] at a ⊢; tauto
theorem swLine {p r : Pt} (a : ¬DefenseLine p r) : ¬DefenseLine (sw p) (sw r) := by
  simp [sw,DefenseLine] at a ⊢;omega
theorem swBd {n : Nat} {p : Pt} (a : OnBoard n p) : OnBoard n (sw p) := by
  simp [sw,OnBoard] at a ⊢;omega
end KCentral
