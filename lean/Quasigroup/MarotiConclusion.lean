import Quasigroup.MarotiPower

/-! The same trichotomy pays for primitive permutation actions and for the square bound on simple quotients. No second order bound occurs. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Equiv Diagonal Subgroup
universe u

theorem PrimitiveSize.price (size : PrimitiveSize.{u}) : PrimitivePrice.{u} := by
  intro α f J j prim
  haveI : Nontrivial α := by
    by_contra! s
    exact (not_subsingleton J) inferInstance
  have inj : Function.Injective (MulAction.toPermHom J α) := J.subtype_injective
  have d := Subgroup.card_dvd_of_injective J.subtype J.subtype_injective
  rw [Nat.card_perm, Nat.card_eq_fintype_card (α := α)] at d
  by_cases small : Fintype.card α ≤ 24
  · exact Maroti.tiny small Fintype.card_pos (Nat.le_of_dvd (Nat.factorial_pos _) d)
  have h : 25 ≤ Fintype.card α := by omega
  have cases := size J α prim inj
  rw [Nat.card_eq_fintype_card (α := α)] at cases
  rcases cases with tiny|prod|poly
  · exact (small tiny).elim
  · exact Maroti.product (Classical.choice prod) h d
  · have b := ((perm_bits J).trans poly).trans (Maroti.polylog h)
    have ge : (25:ℝ) ≤ Fintype.card α := by exact_mod_cast h
    linarith

end QIso.Factors

