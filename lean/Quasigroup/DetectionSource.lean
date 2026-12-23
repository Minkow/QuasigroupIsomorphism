import Quasigroup.DetectionOutput

/-! Tensor two equivariant surjections before taking an arbitrary
section. The two maps may select the same slot or opposite ones. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Detection
open Tensor
universe u v w t r i j l
variable {G : Type u} [Group G]
    {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]
    {M : Type t} [AddCommGroup M] [DistribMulAction G M]
    {A : Type r} [AddCommGroup A] {B : Type i} [AddCommGroup B]
local notation "End" => AddMonoid.End

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y]
attribute [local instance] Tensor.diagonal

local notation "XY" => (End X × End Y)
local notation "Wxy" => (X ⊗[ZMod p] Y)

variable [Module (ZMod p) A] [DistribMulAction G A]
    [Module (ZMod p) B] [DistribMulAction G B]

structure Onto (G X Y : Type*) [Group G] [AddCommGroup X] [AddCommGroup Y]
    [DistribMulAction G X] [DistribMulAction G Y] where
  fn : X →+ Y
  onto : Function.Surjective fn
  law : ∀ (g : G) x, fn (g • x) = g • fn x

namespace Onto
variable (u : Onto G X A) (v : Onto G Y B)

def same (G X : Type*) [Group G] [AddCommGroup X] [DistribMulAction G X] :
    Onto G X X := ⟨AddMonoidHom.id _,Function.surjective_id,fun _ _ => rfl⟩

def tensor : Section G Wxy (A ⊗[ZMod p] B) := by
  let T := TensorProduct.map (u.fn.toZModLinearMap p) (v.fn.toZModLinearMap p)
  refine Section.graphOf T.toAddMonoidHom ?_ ?_
  · intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0,map_zero _⟩
    | add a b ha hb =>
      obtain ⟨a,rfl⟩ := ha
      obtain ⟨b,rfl⟩ := hb
      exact ⟨a+b,map_add _ _ _⟩
    | tmul a b =>
      obtain ⟨x,rfl⟩ := u.onto a
      obtain ⟨y,rfl⟩ := v.onto b
      exact ⟨x ⊗ₜ[ZMod p] y,rfl⟩
  intro g z
  induction z using TensorProduct.induction_on with
  | zero => rw [smul_zero,map_zero,smul_zero]
  | add a b ha hb => rw [smul_add,map_add,ha,hb,map_add,smul_add]
  | tmul x y =>
    rw [Tensor.pure]
    change u.fn (g • x) ⊗ₜ[ZMod p] v.fn (g • y) = g • (u.fn x ⊗ₜ[ZMod p] v.fn y)
    rw [u.law,v.law,Tensor.pure]

def inflate (R : Section G (A ⊗[ZMod p] B) M) :
    Section G Wxy M := (u.tensor v).trans R

end Onto

end QIso.Detection
