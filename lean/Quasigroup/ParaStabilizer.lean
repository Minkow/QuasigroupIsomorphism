import Quasigroup.ParaPointwise

/-! The stabilizer of the first half acts there by actual field matrices.
The determinant kernel will suffice for the parabolic index. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w r
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
    {i j k l a b : I} {x y t : K}

open Side
variable {s : Shape K} {d e : Side}

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

def fixHalf (G I K : Type*) [Group G] [Field K] [DistribMulAction G (V I K)] :
    Subgroup G where
  carrier := {g | ∀ v : V I K, (g • v).2 = 0 ↔ v.2 = 0}
  one_mem' v := by rw [one_smul]
  mul_mem' {g h} a b v := by rw [MulAction.mul_smul,a,b]
  inv_mem' {g} a v := by rw [←a (g⁻¹ • v),smul_inv_smul]

namespace Frame
variable (B : Frame (I := I) s G)

theorem on_levi (l : SpecialLinearGroup I K) : B.levi l ∈ fixHalf G I K := by
  have e (a : SpecialLinearGroup I K) (x : V I K) (m : x.2 = 0) : (B.levi a • x).2 = 0 := by
    have eq : x = (x.1,(0 : I → K)) := Prod.ext rfl m
    rw [eq,B.left]
  intro v
  refine ⟨fun h => ?_,e l v⟩
  have t := e (l⁻¹) _ h
  rwa [map_inv,inv_smul_smul] at t

theorem stabilizes : B.part ≤ fixHalf G I K := by
  refine sup_le ?_ ((Subgroup.closure_le _).mpr ?_)
  · rintro _ ⟨g,rfl⟩
    exact B.on_levi _
  rintro _ ⟨X,m,rfl⟩ v
  rw [B.effect m,up_apply]

theorem restricted (g : fixHalf G I K) (x : I → K) :
    g.val • (x,(0 : I → K)) = (B.leftMatrix g.val *ᵥ x,0) :=
  Prod.ext (B.leftMatrix_apply _ _).symm ((g.property _).mpr rfl)

def leftRep : fixHalf G I K →* Matrix I I K where
  toFun g := B.leftMatrix g.val
  map_one' := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [B.leftMatrix_apply,Subgroup.coe_one,one_smul,one_mulVec]
  map_mul' g h := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [B.leftMatrix_apply,Subgroup.coe_mul,MulAction.mul_smul,B.restricted h,B.restricted g,
      mulVec_mulVec]

end Frame

end QIso.Parabolic
