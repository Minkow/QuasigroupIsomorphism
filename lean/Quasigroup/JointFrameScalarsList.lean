import Quasigroup.JointScalarList
import Quasigroup.WittSpan

/-! Materialize the intrinsic field from its spanning columns. The intermediate tables are bounded by the field size, including when the columns are redundant. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

variable {Q} {R : Subgroup Q.Marginal} {H : Subgroup Q.Marginal}
local notation "Lin" => Module.End

namespace Frames
open Invariants Parabolic Parabolic.Side Signed
variable {K : Type v} [Field K] [Module K Q.X]
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 125000

open Polar
variable (O : Model K Q.X)
variable (S : Twins.Generators R)

def values := combinations (ZMod p) (scalarList S)

theorem scalar_iff (t : matrices Q) : t ∈ values S ↔ t ∈ commuting R :=
  (Polar.generated _ _ _).trans (scalarList_span S t)

def scalars : List (commuting R) :=
  (values S).toList.attachWith (fun f => f ∈ commuting R)
    (fun f h => (scalar_iff S f).mp (Finset.mem_toList.mp h))

theorem all_scalars (x : commuting R) : x ∈ scalars S := by
  rw [scalars,List.mem_attachWith,Finset.mem_toList,scalar_iff]
  exact x.property

theorem size_scalars : (scalars S).length = Nat.card (commuting R) := by
  rw [scalars,List.length_attachWith,Finset.length_toList]
  let e : ↥(values S) ≃ commuting R :=
    ⟨fun x => ⟨x.val,(scalar_iff S _).mp x.property⟩,
     fun x => ⟨x.val,(scalar_iff S _).mpr x.property⟩,fun _ => rfl,fun _ => rfl⟩
  rw [←Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem size_partial (pos : 0 < Q.a) (irr : ¬ Reducible (Q.preimage R) p Q.X)
    (l : List (matrices Q)) (h : ∀ x ∈ l, x ∈ scalarList S) :
    (combinations (ZMod p) l).card ≤ p^Q.a := by
  apply (Finset.card_le_card (partial_le (ZMod p) h)).trans
  change (values S).card ≤ _
  have a := size_scalars S
  rw [scalars,List.length_attachWith,Finset.length_toList] at a
  exact a.le.trans (commuting.size irr pos)

end Frames

end QIso.Tensor.Problem
