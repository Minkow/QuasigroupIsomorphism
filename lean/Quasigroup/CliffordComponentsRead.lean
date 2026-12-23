import Quasigroup.CliffordFormUnits
import Quasigroup.CliffordLinearUnits

/-! A retained row of rank at least nine is homogeneous with the advertised constituent. All coordinates can be taken over the original prime field and have the same action. -/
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
variable (E : Embedded N) {K : Type v} [Field K] [Module K E.U]
open Polar.Symmetry
local notation "Alg" => algebra Q.Marginal.subtype N

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 640000

def copy : E.U ≃+ E.inside :=
  AddEquiv.ofBijective (E.inc.codRestrict E.inside.toAddSubgroup (fun x => ⟨x,rfl⟩))
    ⟨fun _ _ e => E.inj (congrArg Subtype.val e),fun y => by
      obtain ⟨x,e⟩ := (show y.val ∈ E.inc.range from y.property)
      exact ⟨x,Subtype.ext e⟩⟩

theorem copy_apply (x : E.U) : (E.copy x).val = E.inc x := rfl

theorem copy_coeff (g : N) (x : E.U) :
    coefficient Q.Marginal.subtype N g • E.copy x = E.copy (E.act g x) :=
  Subtype.ext (E.eqn g x).symm

theorem copy_inv (g : N) (y : E.inside) :
    E.copy.symm (coefficient Q.Marginal.subtype N g • y) = E.act g (E.copy.symm y) := by
  obtain ⟨x,rfl⟩ := E.copy.surjective y
  rw [E.copy_coeff,E.copy.symm_apply_apply,E.copy.symm_apply_apply]

variable [N.Normal] (i : Q.Irreducible) (a : Primitive Q)

include i a in
theorem copies (w : E.RankOne K) : ∃ n : ℕ, ∃ b : Q.X ≃ₗ[ZMod p] (Fin n → E.U),
    ∀ g x j, b (action N g x) j = E.act g (b x j) := by
  haveI : Nontrivial Q.X := E.inj.nontrivial
  obtain ⟨n,⟨b⟩⟩ := (motion Q.Marginal.subtype N).copies (marginal_irr i) (marginal_prim a)
    E.inside (E.simple i a w)
  let u := b.toAddEquiv.trans (AddEquiv.piCongrRight fun _ => E.copy.symm)
  let z : Q.X ≃ₗ[ZMod p] (Fin n → E.U) :=
    u.toLinearEquiv (fun a x => map_smul (u.toAddMonoidHom.toZModLinearMap p) a x)
  refine ⟨n,z,fun g x j => ?_⟩
  change E.copy.symm (b (coefficient Q.Marginal.subtype N g • x) j) = E.act g (E.copy.symm (b x j))
  rw [map_smul,Pi.smul_apply,E.copy_inv]

end Embedded

namespace Realization
variable (T : Realization N)

theorem rank_one (big : 9 ≤ T.rank) : T.E.RankOne T.K := by
  rcases T.kind with h|⟨O,h⟩
  · exact Embedded.linear_rank T.overK h ((by decide : 2 ≤ 9).trans big)
  exact Embedded.form_rank T.overK h big

theorem copies [N.Normal] (i : Q.Irreducible) (a : Primitive Q) (big : 9 ≤ T.rank) :
    ∃ n : ℕ, ∃ b : Q.X ≃ₗ[ZMod p] (Fin n → T.E.U),
      ∀ g x j, b (action N g x) j = T.E.act g (b x j) :=
  T.E.copies i a (T.rank_one big)

end Realization

end QIso.Clifford

