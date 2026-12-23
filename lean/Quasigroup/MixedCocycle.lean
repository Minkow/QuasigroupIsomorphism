import Quasigroup.RotationFamily
import Quasigroup.RootPrimitive
import Quasigroup.AdProjection

/-! Coboundaries in the mixed orientation for a group with the
displayed rectangular generators and block rotations. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest
open Gluing Module
universe u v w d
variable {I : Type v} {B : I → Type w} [∀ i, AddCommGroup (B i)]
  {i j k l : I}

open Gluing.Patch
variable {K : Type d} [Field K] [∀ i, Module K (B i)] {G : Type u} [Group G]
    [DistribMulAction G (Blocks B)]

attribute [local instance] contra Tensor.diagonal adjoint
attribute [local instance 2000] adjointSmul
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime]
namespace Rotations
variable (F : Rotations p K B G) (R : Roots K B G)
   [Finite (Blocks B)] [Finite G] [char : CharP K p]

variable (P : Patch G (Maps B))

include char
omit [Finite G] in
theorem supported (zero : ∀ i, P.error (F.s i) = 0) : R.Supported P := by
  letI : ∀ i, Module (ZMod p) (B i) := fun i => primeSpace p K (B i)
  letI : FiniteDimensional (ZMod p) (Blocks B) := Module.Finite.of_finite
  letI : Finite (Maps B) := finite_homs _ _
  intro i j h X
  letI := primeSpace p K (B j →ₗ[K] B i)
  have fix (f : Maps B) : F.test i j (Maps B) f ∈ Shear.fixed (R.σ h) (Maps B) := by
    intro Y
    change R.root i j h Y • _ = _
    rw [show F.test i j (Maps B) f = _ from
      (F.axis i).adjoint_projection (p := p) (F.axis j) R h f,R.fix_rectangle]
  have e : P.error (F.s j)⁻¹ = 0 := P.homogeneous.inv_mem (zero j)
  have d := Shear.support (p := p) P ((F.axis i).shear (F.axis j) R h) (zero _) e fix X
  exact d.symm.trans ((F.axis i).adjoint_projection (p := p) (F.axis j) R h _)

include R F in
theorem mixed (e : B k) (φ : B k →ₗ[K] K) (he : φ e = 1)
    (L : ∀ i, B k →ₗ[K] B i) (U : ∀ i, B i →ₗ[K] B k)
    (split : ∀ i v, U i (L i v) = v)
    (room : ∀ r, ∃ l, l ≠ k ∧ l ≠ r) : P.Principal := by
  letI : ∀ i, Module (ZMod p) (B i) := fun i => primeSpace p K (B i)
  apply F.normalize R P
  intro Q zero
  exact Roots.solve_supported (F.supported R Q zero) e φ he L U split room

end Rotations
end QIso.BlockTest
