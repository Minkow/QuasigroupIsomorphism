import Quasigroup.BatchSliceScan
import Quasigroup.RowBudget
import Quasigroup.LayerRun
import Quasigroup.InitialBudget

/-! The row product bound descends through both kinds of restriction and both children of any split. This argument does not bound the whole kernel by the size of a row. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchSlice
open Glue Glue.Active Glue.Family Finset
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 15200

def Cap (C : Call V a b O) (n k : ℕ) := ∀ i, Nat.card (C.K i) ≤ n^k

variable (h : Cap C n k)
include h

theorem before (p : C.BasePass) : Cap p.next n k := h

theorem afterCut (p : C.UnaryPass) : Cap p.next n k :=
  fun i => (Nat.card_le_card_of_injective _ (C.A.unary i).subtype_injective).trans (h i)

theorem coarse (s : C.Split) : Cap s.top n k :=
  fun i => (Nat.card_le_card_of_surjective _
    (QuotientGroup.mk'_surjective (layer C.K i))).trans (h i)

theorem fine (s : C.Split) (g : C.H) (valid : s.top.ok (s.q g)) :
    Cap (s.bottom g valid) n k :=
  fun i => (Nat.card_le_card_of_injective _ (layer C.K i).subtype_injective).trans (h i)

abbrev allRows (C : Call V a b O) := Atom C.K (fun j : V.Strip a => j.val)

theorem trials (base : Fintype.card α ≤ n) (big : 2 ≤ n) :
    (list (allRows C)).length ≤ n^(2*a+k*a) := by
  have d : Nat.card (V.Strip a) ≤ n^(2*a) := by
    rw [pow_mul]
    exact (V.lines a).trans (Nat.pow_le_pow_left
      ((Nat.add_le_add_right base 1).trans (RowCost.n_one big)) _)
  rw [pow_add,pow_mul n k]
  exact (length (pow_pos (by omega : 0 < n) k) h (fun j : V.Strip a => j.property.2)).trans
    (Nat.mul_le_mul_right _ d)

end QIso.BatchSlice

