import Quasigroup.CliffordCenter
import Quasigroup.JointPrimitiveLaw

/-! The irreducibility and primitivity used for a tensor marginal imply the hypotheses on the generated ring. In this step the normal subgroup may act reducibly. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Clifford
open Submodule Module
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {R : Type w} [Ring R] [Module R V]

open Tensor Tensor.Problem Tensor.Problem.NaturalAction CyclicScan Subgroup
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p}
  {N : Subgroup Q.Marginal} [N.Normal]

theorem marginal_irr (h : Q.Irreducible) :
    (motion Q.Marginal.subtype N).Irreducible := by
  intro U e
  let W := U.toZModSubmodule p
  by_contra bad
  apply h
  refine ⟨W,fun g x m => e (Q.singleMap g.val) x m,?_,?_⟩
  · intro a
    apply bad
    left
    apply (AddSubgroup.toZModSubmodule p).injective
    rwa [OrderIso.map_bot]
  intro a
  apply bad
  right
  apply (AddSubgroup.toZModSubmodule p).injective
  rwa [OrderIso.map_top]

theorem marginal_prim (h : Primitive Q) :
    (motion Q.Marginal.subtype N).Primitive := by
  intro I _ U _ b d
  by_contra t
  letI := not_subsingleton_iff_nontrivial.mp t
  letI : Module (ZMod p) U := (U.toZModSubmodule p).module
  letI : FiniteDimensional (ZMod p) U := Module.Finite.of_finite
  let f : Q.X ≃ₗ[ZMod p] (I → U) :=
    b.toLinearEquiv (fun a x => map_smul (b.toAddMonoidHom.toZModLinearMap p) a x)
  apply h I U f
  exact fun g _ => d (Q.singleMap g)

theorem marginal_center (a : 0 < Q.a) (h : Q.Irreducible) (d : Primitive Q) :
    Nat.card (center N) < p^Q.a := by
  haveI : Nontrivial Q.X := finrank_pos_iff.mp a
  have z := center_bound (marginal_irr (N := N) h) (marginal_prim d)
    Q.Marginal.subtype_injective
  have e : Nat.card Q.X = p^Q.a := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card,ZMod.card]
  exact z.trans_eq e

end QIso.Clifford

