import Quasigroup.CliffordEmbedded

/-! The ground characteristic of a constituent and its exact dimension factorization follow just from the additive embedding. No compatibility of two scalar structures is postulated. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Clifford
open Submodule Module
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {R : Type w} [Ring R] [Module R V]

open Tensor Tensor.Problem Tensor.Problem.NaturalAction CyclicScan Subgroup
  Cut Moving
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p}
  {m l c d : ℕ}

variable {N : Subgroup Q.Marginal}

namespace Embedded
variable (E : Embedded N) {K : Type t} [Field K] [Module K E.U]

theorem finite_field (K : Type t) [Field K] [Module K E.U] : Finite K := by
  obtain ⟨x,z⟩ := exists_ne (0 : E.U)
  exact Finite.of_injective _ (smul_left_injective K z)

theorem char_field (K : Type t) [Field K] [Module K E.U] : CharP K p := by
  obtain ⟨x,z⟩ := exists_ne (0 : E.U)
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  apply smul_left_injective K z
  change (p : K) • x = (0 : K) • x
  rw [Nat.cast_smul_eq_nsmul,← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,
    zero_smul,zero_smul]

theorem size : Nat.card E.U = p^finrank (ZMod p) E.U := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card,ZMod.card]

theorem degree (K : Type t) [Field K] [Module K E.U] :
    ∃ f : ℕ, 0 < f ∧ Nat.card K = p^f ∧ f * finrank K E.U = finrank (ZMod p) E.U := by
  haveI := E.finite_field K
  haveI := E.char_field K
  letI := ZMod.algebra K p
  letI : FiniteDimensional (ZMod p) K := Module.Finite.of_finite
  let f := finrank (ZMod p) K
  have e : Nat.card K = p^f := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card,ZMod.card]
  refine ⟨f,Module.finrank_pos,e,?_⟩
  have r := E.size
  rw [Module.natCard_eq_pow_finrank (K := K),e,←pow_mul] at r
  exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le) r

end Embedded

end QIso.Clifford

