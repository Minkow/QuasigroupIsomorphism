import Quasigroup.AxisScaleBoard
import Quasigroup.AxisScaleStage
import Quasigroup.FibreResidualPositions

/-! Use the actual answer subgroup and the generating list recorded by the root comparison. Its map to the preceding model may have a kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisReturn
open Glue Glue.Active Gluing Short Schreier Family FibrePass FibreRead FibreAction FibreScale FibreMeter
open Clifford PrimeCuts KnownBoard RowCost
universe u
variable {α O T : Type u} [Fintype α] [Group O] [Finite O] {P : Table α} {V : Family P}
    {n k c m : ℕ} {ε : ℝ} {C : Call V 3 (fun _ => (k:ℝ)*m) O}
    (p : Provider O n k c ε) (size : Fintype.card α ≤ n)
    (room : m ≤ costLog n) (t : Input C T n k) (A : Frame C (maximum n k))
    {a : ℕ} [Fact a.Prime] (f : Chart a C.K) (S : Slots (C.D.linear f) a)
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 25000
set_option synthInstance.maxHeartbeats 462000

variable (M : C.Ready) (ne : prime C.K ≠ 0)

open FibreWindow
variable (s : InputStage f S M n ε)

open AxisScale FibreResidual

abbrev group := (M.laws f).answer S (depth n ε)

def front : Board (group f S M (n := n) (ε := ε)) :=
  A.A.base.pull (group f S M).subtype

omit [Finite O] in
theorem faithful : (front (n := n) (ε := ε) A f S M).Based := by
  intro g h
  exact Subtype.ext (A.A.based g.val h)

def map : group f S M (n := n) (ε := ε) →* O :=
  C.σ.comp (group f S M).subtype

include p size room in
theorem controlled : Bound (map (n := n) (ε := ε) f S M) n k 0 :=
  (FibreScale.initial p.w size room C).mono _ (group f S M).subtype_injective

include p in
theorem points : (front (n := n) (ε := ε) A f S M).degree ≤ enlarge n ε :=
  ((Nat.le_add_right _ _).trans A.paid).trans (FibreScale.degree p.w p.top)

end QIso.AxisReturn

