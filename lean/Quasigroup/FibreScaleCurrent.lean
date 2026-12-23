import Quasigroup.FibreScaleModel
import Quasigroup.FibreScaleSlots

/-! Each current base action is supplied by the recursive display. Use the original map to charge the kernel regardless of how many intermediate layers have been removed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreScale
open Short Schreier Glue Factors KnownBoard Clifford PrimeCuts FibreLink
universe u
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 360000
open Carry Glue.Family FibreAction
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {m : ℕ} {l : List Axis.{u}} (w : Ready n c ε)
    (top : k ≤ tableZ n ε ^ 6) (big : Fintype.card α ≤ n) (room : m ≤ costLog n)
    (C : Call V 3 (fun _ => (k:ℝ)*m) O)

include w big room in
theorem funded : Paid C.σ n k := by
  have t := C.costs (c := (k : ℝ)) (l := costLog n)
    (fun _ => by gcongr) (big.trans (binary w.core.big)) (by positivity)
  constructor
  · exact t.1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have h := t.2
  rw [←mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

variable [Finite O] (p : WideBoard.Model O l n c ε) (law : KnownBoard.Laws.{u} c)
    (D : Frame C (maximum n k))

omit [Finite O] in
include w top in
theorem fits : D.A.base.degree ≤ enlarge n ε :=
  (Nat.le_add_right _ _).trans (D.paid.trans (degree w top))

def current : BatchWalk.Access C.G (enlarge n ε) c (tune ε) :=
  access w top p C.σ (funded w big room C) law D.A.base D.A.based (fits w top C D)

end QIso.FibreScale

