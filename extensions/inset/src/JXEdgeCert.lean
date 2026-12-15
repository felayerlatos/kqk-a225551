import JXBankA
import JXBankB
import JXBankC
import JXBankD
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far)
open KQKLab.Local
open KQKLab.Matrix
namespace KQKLab.Push

theorem walls : Covered := by
  intro k lo z a
  have enum : k ∈ [0,1,2,3,4] ∨ k ∈ [5,6,7,8,9,10] ∨ k ∈ [11,12,13,14,15,16] ∨ k ∈ [17,18,19,20,21] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false];omega
  rcases enum with m|m|m|m
  · exact pay_bank auditA m a
  · exact pay_bank auditB m a
  · exact pay_bank auditC m a
  · exact pay_bank auditD m a

/-- A physically impossible placement can be included on the right of
an inclusion. Only actual starts are transported to the wall table. -/
def shelf (z : Pt) (k : ℤ) :=
  if k < 0 then 0 else marks (min 22 k.toNat) z ||| diff all (fieldAt z)

theorem shelf_win {n k : ℕ} {c : ℤ} {w q b : Pt}
    (hn : 18≤n) (budget : c≤(k:ℤ)) (st : Start n w q b)
    (bw : Box 6 (sub w b)) (bit : LocalBit (shelf (wall n b) c) w q b) :
    Win n k w q b := by
  unfold LocalBit shelf at bit
  split at bit
  · exact (bit_empty bit).elim
  have real := real_field hn st bw
  have t := (pOr.mp bit).resolve_right (fun x => (pDiff.mp x).2 real)
  have res := marks_sound walls hn (k:=min 22 c.toNat) (by omega) st.2.2.1 w q bw t
  exact KnightRun.liftBudget (res.2 st) (by omega)

#print axioms walls
#print axioms shelf_win
end KQKLab.Push
