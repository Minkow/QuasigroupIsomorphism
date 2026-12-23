import Quasigroup.CallCostFits
import Quasigroup.MixedBudget

/-! Charge only the layer width. The budget remaining on its lower subspace pays for all subsequent layers. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CallCost
open Gluing Gluing.Calls Short Glue Schreier Tensor
universe u v w
variable {G : Type u} [Group G] [Finite G] {M : Type v} [AddCommGroup M]
    [DistribMulAction G M] {A B : G → Prop} {n b c : ℕ}
set_option maxHeartbeats 1400000

open Mixed

theorem mono {i j N : ℕ} (h : i ≤ j) : budget N i ≤ budget N j :=
  Nat.mul_le_mul (Nat.pow_le_pow_left h 11) (Nat.add_le_add_left (increase h) 1)

variable {V : Type v} [AddCommGroup V] [Finite V] {D E : AddSubgroup V}

theorem inside (h : D ≤ E) :
    width (Section.Layer D E) + width D ≤ width E := by
  let e : D ≃ D.comap E.subtype :=
    ⟨fun x => ⟨⟨x.val,h x.property⟩,x.property⟩,fun y => ⟨y.val.val,y.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  have c : width D = width (D.comap E.subtype) := congrArg (Nat.log 2) (Nat.card_congr e)
  rw [c]
  exact width_split (D.comap E.subtype)

theorem split_budget (N : ℕ) (h : D ≤ E) :
    budget N (width (Section.Layer D E)) + budget N (width D) ≤ budget N (width E) :=
  additive (inside h)

end QIso.CallCost

