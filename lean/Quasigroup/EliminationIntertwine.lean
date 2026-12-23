import Quasigroup.EliminationPotential

/-! The kernel of the generator commutation equations consists precisely
of all equivariant maps, in the actual characteristic. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Elimination
open Gluing Gluing.Patch Short Tensor Module
universe u v w t i r
variable {G : Type u} [Group G] {p : ℕ}
    {M : Type v} [AddCommGroup M] [DistribMulAction G M]
    {W : Type w} [AddCommGroup W] [Module (ZMod p) W] [DistribMulAction G W]
    {n : ℕ} (e : W ≃ₗ[ZMod p] (Fin n → ZMod p))
    (P : Patch G M) (S : List G) (θ : M →+ W)

variable [Module (ZMod p) M]

def defect (p : ℕ) (M W : Type*) [AddCommGroup M] [AddCommGroup W]
    [Module (ZMod p) M] [Module (ZMod p) W]
    [DistribMulAction G M] [DistribMulAction G W] (g : G) :
    End (ZMod p) (M →ₗ[ZMod p] W) where
  toFun f := f.comp (operator p M g) - (operator p W g).comp f
  map_add' f h := by
    ext x
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.add_apply,map_add,
      add_sub_add_comm]
  map_smul' c f := by
    ext x
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,map_smul,
      RingHom.id_apply,smul_sub]

def Equivariant (G : Type u) [Group G] [DistribMulAction G M] [DistribMulAction G W]
    (f : M →ₗ[ZMod p] W) := ∀ (g : G) (x : M), f (g • x) = g • f x

variable (f : M →ₗ[ZMod p] W)

def agrees (G : Type u) [Group G] [DistribMulAction G M] [DistribMulAction G W] :
    Subgroup G where
  carrier := {g : G | ∀ x : M, f (g • x) = g • f x}
  one_mem' := fun x => by rw [one_smul,one_smul]
  mul_mem' := fun {g h} a b x => by rw [mul_smul,a,b,mul_smul]
  inv_mem' := fun {g} a x => by
    apply MulAction.injective g
    change g • f (g⁻¹ • x) = g • g⁻¹ • f x
    rw [← a,smul_inv_smul,smul_inv_smul]

theorem defect_eq (g : G) :
    defect p M W g f = 0 ↔ g ∈ agrees f G := by
  change f.comp (operator p M g) - (operator p W g).comp f = 0 ↔ _
  rw [sub_eq_zero]
  exact ⟨fun e x => LinearMap.congr_fun e x,fun h => LinearMap.ext h⟩

theorem defect_all (gen : groupOf S = ⊤) :
    (∀ g ∈ S, defect p M W g f = 0) ↔ Equivariant G f := by
  constructor
  · intro h
    have l : groupOf S ≤ agrees f G :=
      (Subgroup.closure_le _).mpr (fun g m => (defect_eq f g).mp (h g m))
    rw [gen] at l
    exact fun g => l (Subgroup.mem_top g)
  exact fun h g _ => (defect_eq f g).mpr (h g)

end QIso.Elimination
