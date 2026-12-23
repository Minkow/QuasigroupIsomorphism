import Quasigroup.OrdinaryFamily

/-! Finite equivariant sums of endomorphisms resolving the identity.
The individual maps need not be idempotents. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Ordinary
open Gluing Gluing.Patch BlockTest Tensor Separation
attribute [local instance] contra Tensor.diagonal
universe u v w t r i
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
    {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]

open Parabolic
variable {J : Type i} [Fintype J] {A : J → Type t}
    [∀ j, AddCommGroup (A j)] [∀ j, DistribMulAction G (A j)]
    (legs : ∀ j, Leg G X (A j))
    (covers : ∀ x, (∑ j, (legs j).back ((legs j).out x)) = x)

include covers

theorem resolve (h : ∀ j, HOneZero G (A j)) : HOneZero G X := by
  intro P
  choose z e using fun i => (legs i).one P (h i)
  refine ⟨∑ i, z i,fun g => ?_⟩
  calc
    _ = ∑ i, (legs i).back ((legs i).out (P.error g)) := (covers _).symm
    _ = ∑ i, (g • z i - z i) := Finset.sum_congr rfl (fun i _ => e i g)
    _ = _ := by rw [Finset.sum_sub_distrib,Finset.smul_sum]

variable [Module (ZMod p) X] [∀ i, Module (ZMod p) (A i)] [Module (ZMod p) Y]

theorem tensor_resolution (z : X ⊗[ZMod p] Y) :
    (∑ i, ((legs i).extend Y).back (((legs i).extend Y).out z)) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,Finset.sum_add_distrib,hx,hy]
  | tmul x y =>
    simp only [Leg.extend,LinearMap.toAddMonoidHom_coe,LinearMap.rTensor_tmul]
    change (∑ i, (legs i).back ((legs i).out x) ⊗ₜ[ZMod p] y) = _
    rw [←TensorProduct.sum_tmul,covers]

theorem tensors (h : ∀ i, HOneZero G (A i ⊗[ZMod p] Y)) :
    HOneZero G (X ⊗[ZMod p] Y) :=
  resolve (fun i => (legs i).extend Y) (tensor_resolution legs covers) h

omit [Module (ZMod p) Y] in
theorem square (h : ∀ i j, HOneZero G (A i ⊗[ZMod p] A j)) :
    HOneZero G (X ⊗[ZMod p] X) :=
  tensors legs covers (fun i => flip (tensors legs covers (fun j => h j i)))

end QIso.Ordinary
