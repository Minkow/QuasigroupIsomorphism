import Quasigroup.SimultaneousLift

/-! The flag lifting assertion for a product of special linear
groups acting on actual blocks. The ambient subgroup needs to
contain just one suitable lift of each diagonal element. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.BlockTest.Factors
open Matrix Standard Gluing Gluing.Patch Tensor
attribute [local instance] naturalAction contra Tensor.diagonal
universe i u v w t d r
variable {p : ℕ} [Fact p.Prime] (F : Factors.{i,u,v} p)

open FlagLift

variable {F} {n : ℕ} {A : Fin n → Type t} [∀ j, AddCommGroup (A j)]
    [∀ j, DistribMulAction F.group (A j)] [∀ j, Module (ZMod p) (A j)] [∀ j, Finite (A j)]

theorem rectangles (slots : ∀ i, F.Slot (A i)) : Rectangles p F.group A := by
  intro i j _ M _ _ _ _ R
  letI : Finite (Covector p (A j)) := finite_homs _ _
  exact (slots j).dual.tensor (slots i) R

theorem simultaneous_lift (slots : ∀ i, F.Slot (A i))
    (H : Subgroup (AddMonoid.End (∀ i, A i))ˣ)
    (lifts : ∀ g : F.group, ∃ x ∈ H, Upper g x.val) :
    ∃ z : (AddMonoid.End (∀ i, A i))ˣ, Upper (1 : F.group) z.val ∧
      ∀ g : F.group, z * rep (∀ i, A i) g * z⁻¹ ∈ H :=
  lift_group H lifts (rectangles slots)

end QIso.BlockTest.Factors
