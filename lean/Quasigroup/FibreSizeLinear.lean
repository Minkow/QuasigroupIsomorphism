import Quasigroup.LeafCases

/-! The number of shifts in the additive return is a dimension. Its order bound uses a product only inside a logarithm. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreSize
open Glue Active Equiv
universe u
variable {G H Z : Type u} [Group G] [Group H] [Group Z]
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19000
open Finset
variable {I J : Type u} {K : I → Type u} [∀ i, Group (K i)] {strip : J → Finset I}
  {A : System K strip} (F : SimpleBuild K)
open Module
variable {p : ℕ} [Fact p.Prime] {E : Type u} [AddCommGroup E] [Module (ZMod p) E]

theorem basis_count (L : Submodule (ZMod p) E) :
    (Family.Call.basisSet L).ncard = Module.finrank (ZMod p) L := by
  rw [Family.Call.basisSet,Set.ncard_image_of_injective _ L.injective_subtype,
    Set.ncard_range_of_injective (Basis.ofVectorSpace (ZMod p) L).injective,
    Module.finrank_eq_nat_card_basis (Basis.ofVectorSpace (ZMod p) L)]

variable [Fintype I] [∀ i, Finite (K i)] (c : Chart p K)

theorem vector (L : Submodule (ZMod p) (∀ i, c.E i)) :
    (Family.Call.basisSet L).ncard ≤ ∑ i, Nat.card (K i) := by
  letI : Module.Finite (ZMod p) L := Module.Finite.of_finite
  rw [basis_count]
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  have r : 2 ≤ Nat.card (ZMod p) := Finite.one_lt_card
  refine (Nat.pow_le_pow_left r _).trans ?_
  rw [←Module.natCard_eq_pow_finrank (K := ZMod p) (V := L)]
  refine (Nat.card_le_card_of_injective _ L.injective_subtype).trans ?_
  rw [Nat.card_pi,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' (fun i _ => (c.order i).trans_le (Nat.lt_two_pow_self.le))
end QIso.FibreSize

