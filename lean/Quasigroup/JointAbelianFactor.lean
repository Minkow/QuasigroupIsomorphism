import Quasigroup.JointStableGroup

/-! A multiplicative function to a commutative monoid is trivial on a perfect subgroup. Its multiplication law need only hold inside that subgroup. -/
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

theorem derived_factor {G : Type*} [Group G] {U : Subgroup G} {C : Type*} [CommMonoid C]
    (f : G → C) (one : f 1 = 1)
    (mul : ∀ g ∈ U, ∀ h ∈ U, f (g*h) = f g * f h)
    (a : G) (ha : a ∈ ⁅U,U⁆) : f a = 1 := by
  let N : Subgroup G := {
    carrier := {g | g ∈ U ∧ f g = 1}
    one_mem' := ⟨U.one_mem,one⟩
    mul_mem' := fun {g h} u v =>
      ⟨U.mul_mem u.1 v.1,by rw [mul g u.1 h v.1,u.2,v.2,mul_one]⟩
    inv_mem' := by
      intro g u
      have e := mul g u.1 g⁻¹ (U.inv_mem u.1)
      rw [mul_inv_cancel,one,u.2,one_mul] at e
      exact ⟨U.inv_mem u.1,e.symm⟩ }
  have bound : ⁅U,U⁆ ≤ N := by
    apply Subgroup.commutator_le.mpr
    intro g u h v
    refine ⟨commutator_le_self U (commutator_mem_commutator u v),?_⟩
    have k := U.inv_mem (U.mul_mem v u)
    rw [show ⁅g,h⁆ = g*h*(h*g)⁻¹ by rw [commutatorElement_def,mul_inv_rev,mul_assoc (g*h)],
      mul _ (U.mul_mem u v) _ k,mul _ u _ v,mul_comm (f g),← mul _ v _ u,
      ←mul _ (U.mul_mem v u) _ k,mul_inv_cancel,one]
  exact (bound ha).2

end QIso.Tensor.Problem
