import Quasigroup.FibreWindowAccess
import Quasigroup.FibreWindowItem
import Quasigroup.FibreWindowPrice

/-! Run all graph comparisons over the actual image of the current projection. Both pivot and entry requests are discharged by the same original provider. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreWindow
open Glue Glue.Active Gluing Short Schreier Family FibrePass FibreRead FibreAction FibreScale FibreMeter
open Clifford PrimeCuts KnownBoard RowCost
universe u
variable {α O T : Type u} [Fintype α] [Group O] [Finite O] {P : Table α} {V : Family P}
    {n k c m : ℕ} {ε : ℝ} {C : Call V 3 (fun _ => (k:ℝ)*m) O}
    (p : Provider O n k c ε) (size : Fintype.card α ≤ n)
    (room : m ≤ costLog n) (t : Input C T n k) (A : Frame C (maximum n k))
    {a : ℕ} [Fact a.Prime] (f : Chart a C.K) (S : Slots (C.D.linear f) a)
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 25000
set_option synthInstance.maxHeartbeats 370000

variable (M : C.Ready) (ne : prime C.K ≠ 0)

include p size in
omit [Fact a.Prime] in
theorem root_bound (V : Family P) :
    Nat.card (FibreWindow.Index V.Names (depth n ε)) ≤ 2^(80*tableZ n ε^2*costLog n) := by
  change Nat.card ↥{A : Finset V.Names | A.card ≤ 8*depth n ε} ≤ _
  rw [Nat.card_coe_set_eq]
  refine (RowCost.roots V size p.w.core.big (FibreLink.positive p.w.toReady)).trans ?_
  refine (Nat.pow_le_pow_left (KnownBoard.binary p.w.core.big) _).trans_eq ?_
  rw [←pow_mul,Nat.mul_comm]

def plan (ne : prime C.K ≠ 0) : FibreMeter.Task
    (grid (M.laws f) S (depth n ε) 0 (M.compare f).target)
    (profile p.w k) (inner n c ε) := by
  let B := windowColors p size room t A f S
  let H := realLift t A.A
  refine ⟨⟨(Nat.card_le_card_of_injective _ C.proj.range.subtype_injective).trans
      (FibreLink.full p.w.toReady size room (p.p.order p.w.toReady) C),
    root_bound p size V,root_bound p size V⟩,
    item (M.laws f) S _ 0 _ H B,valid _ _ _ _ _ _ _ ?_,pivotColors p size room A⟩
  intro i
  exact (FibreSlot.window t f ne size p.w.core.big (FibreLink.positive p.w.toReady) p.top
    i.val).trans (graph_size p.w)

def solve (ne : prime C.K ≠ 0) : Evaluation
    (grid (M.laws f) S (depth n ε) 0 (M.compare f).target).covers
    (profile p.w k) (inner n c ε) :=
  (plan p size room t A f S M ne).solve _ (viewed A.A) (gens t) (full t)

end QIso.FibreWindow

