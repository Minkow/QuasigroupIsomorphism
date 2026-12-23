import Quasigroup.SignedQuadraticKey
import Quasigroup.SignedIndexResidual

/-! The cost of imposing the quadratic refinement on an arbitrary
isometry group is at most the number of signed vectors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

open Moving
variable {g r : G} {H D : Subgroup G}

variable {F : Component s I G} {C J B : Set I} {form : Bool}

variable {z v w : V I K}

def refining (s : Shape K) (I : Type v) [Fintype I] (G : Type w) [Group G]
    [DistribMulAction G (V I K)] : Subgroup G where
  carrier := {g | s.Skew → ∀ z : V I K, singular (g • z) = singular z}
  one_mem' _ _ := by rw [one_smul]
  mul_mem' {g r} u v sk z := by rw [mul_smul,u sk,v sk]
  inv_mem' {g} u sk z := by
    simpa only [smul_inv_smul] using (u sk (g⁻¹ • z)).symm

theorem Component.refinement_index [Finite K] (F : Component s I G) (H : Subgroup G) :
    (H ⊓ refining s I G).relIndex H ≤ Nat.card (V I K) := by
  apply right_index _ _ (fun g : H => quadraticKey K I g.val)
  intro a b eq
  refine ⟨H.mul_mem a.property (H.inv_mem b.property),?_⟩
  intro sk z
  rw [mul_smul,(F.iso _).refinement (F.iso _) sk eq,smul_inv_smul]

theorem Component.inside (F : Component s I G) :
    F.region form C ≤ refining s I G := fun _ m => F.quadratic m

end QIso.Signed
