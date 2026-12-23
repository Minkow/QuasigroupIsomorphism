import Quasigroup.JointNaturalMatrices
import Quasigroup.NaturalScalar

/-! Identify the full endomorphism field intrinsically. A natural special linear subgroup over any witness field forces that field to be the entire commuting algebra. -/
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

namespace Invariants
variable {K : Type v} [Field K] [Module K Q.X] (e : Over K R)

open Matrix
open scoped Matrix
variable {I : Type v} [Fintype I] [DecidableEq I] (b : Q.X ≃ₗ[K] (I → K))

def Over.scaling : K →+* commuting R where
  toFun a := ⟨(AddMonoidHom.mk' (fun x : Q.X => a • x) (smul_add a)).toZModLinearMap p,
    fun g x => (e g.val g.property a x).symm⟩
  map_zero' := Subtype.ext (LinearMap.ext fun x => zero_smul K x)
  map_one' := Subtype.ext (LinearMap.ext fun x => one_smul K x)
  map_add' a c := Subtype.ext (LinearMap.ext fun x => add_smul a c x)
  map_mul' a c := Subtype.ext (LinearMap.ext fun x => mul_smul a c x)

variable [Nontrivial I] (a : ContainsSL K R)

include a b in
theorem Over.onto_scaling : Function.Surjective e.scaling := by
  intro f
  let t : (I → K) →+ (I → K) := b.toLinearMap.toAddMonoidHom.comp
    (f.val.toAddMonoidHom.comp b.symm.toLinearMap.toAddMonoidHom)
  have c (g : R) (v : I → K) : t (e.matrices b g *ᵥ v) = e.matrices b g *ᵥ t v := by
    rw [e.law,e.law]
    change b (f.val (b.symm (b (g.val.val (b.symm v))))) =
      b (g.val.val (b.symm (b (f.val (b.symm v)))))
    rw [b.symm_apply_apply,b.symm_apply_apply,f.property g]
  obtain ⟨z,h⟩ := Twins.Natural.scalar (a.full e b) t c
  refine ⟨z,Subtype.ext (LinearMap.ext fun x => b.injective ?_)⟩
  have j := h (b x)
  change b (f.val (b.symm (b x))) = z • b x at j
  rw [b.symm_apply_apply,←map_smul] at j
  exact j.symm

def Over.identification (pos : 0 < Q.a) (b : Q.X ≃ₗ[K] (I → K))
    (a : ContainsSL K R) : K ≃+* commuting R := by
  letI : Nontrivial Q.X := Module.finrank_pos_iff.mp pos
  exact RingEquiv.ofBijective e.scaling ⟨e.scaling.injective,e.onto_scaling b a⟩

end Invariants

end QIso.Tensor.Problem
