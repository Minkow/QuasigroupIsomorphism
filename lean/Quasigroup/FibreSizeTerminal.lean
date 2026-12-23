import Quasigroup.FibreSizeSimple
import Quasigroup.FibreSizeLinear
import Quasigroup.FibreLinearSize
import Quasigroup.FibrePassInput

/-! The two kinds of terminal shifts obey the same bound by a sum of orders. The independent coordinate cap is sufficient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreSize
open Glue Glue.Active Glue.Family Finset
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 17500
open FibrePass Short Schreier Gluing.Patch
variable {X : Type u}
variable (t : Input C X n k)
variable (m : C.Ready) (full : C.A.Full) (endCase : entire C.K)

theorem shifts : (C.terminal m full endCase).shifts.ncard ≤ ∑ i, Nat.card (C.K i) := by
  unfold Call.terminal
  split
  · exact moves _ _ _
  rename_i nz
  letI : Fact (prime C.K).Prime := ⟨(Active.vector endCase nz).1⟩
  let c := Chart.ofLeaf endCase nz
  refine (Set.ncard_image_le (Set.toFinite _)).trans ((FibreLinear.ncard (c.equations C.A)).trans ?_)
  exact sum_le_sum fun i _ => (c.order i).le

include t in
theorem slot_bound : (C.terminal m full endCase).shifts.ncard ≤ Nat.card V.Names * n^k := by
  refine (shifts m full endCase).trans ?_
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => t.cap i)
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card] using h
end QIso.FibreSize

