import Quasigroup.RowChain
import Quasigroup.OddObstruction

/-! Pull the actual action back along the quotient from the original
matrix algebra. The row bound is measured in the original degree,
not in the dimension of the obstruction group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence
open Gluing MulOpposite Short
universe u v w t
variable {R : Type u} [Ring R] {F : Type v} [Field F] [Finite F] {m : ℕ}
    (ρ : R →+* Matrix (Fin m) (Fin m) F)
    {B : Type w} [Ring B] [StarRing B]
    (π : R →+* B) (faithful : Function.Injective ρ) (onto : Function.Surjective π)

namespace Layer
variable (L : Layer B)
include onto

theorem right_multiplication :
    letI : Module Rᵐᵒᵖ L.space := Module.compHom _ (RingHom.op π)
    Rows.Acts R L.approx L.space := by
  letI : Module Rᵐᵒᵖ L.space := Module.compHom _ (RingHom.op π)
  intro g
  obtain ⟨r,hr⟩ := onto ((g.val⁻¹ : Bˣ) : B)
  refine ⟨op r,?_⟩
  intro x
  change L.right _ x = L.right (π r) x
  rw [hr]

variable [Finite R]

theorem module_size : Nat.card L.space ≤ Nat.card R := by
  letI : Finite B := Finite.of_surjective _ onto
  have l : Nat.card L.space ≤ Nat.card (B ⧸ L.traces) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  exact l.trans ((Nat.card_le_card_of_surjective _ (QuotientAddGroup.mk'_surjective L.traces)).trans
    (Nat.card_le_card_of_surjective _ onto))

include faithful

theorem search_bound (q : L.space) :
    ∃ n ≤ Nat.log2 (Nat.card R),
      Nonempty ((L.centered q).Program (-q) n (Nat.card F ^ m)) := by
  letI : Finite B := Finite.of_surjective _ onto
  letI : Module Rᵐᵒᵖ L.space := Module.compHom _ (RingHom.op π)
  obtain ⟨n,s,h⟩ := Rows.stages ρ faithful (L.right_multiplication π onto)
  refine ⟨n,(Nat.le_log2 Nat.card_pos.ne').mpr ?_,⟨(L.centered q).program (-q) s⟩⟩
  exact ((Nat.le_log2 Nat.card_pos.ne').mp h).trans (L.module_size π onto)

end Layer
end QIso.Congruence
