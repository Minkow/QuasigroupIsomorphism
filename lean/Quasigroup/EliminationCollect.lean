import Quasigroup.EliminationProbes

/-! Assemble the computed list into one detector. Its kernel depends
only on the representation, independent of pivots and the generating list. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Elimination
open Gluing Gluing.Patch Short Tensor Module
universe u v w t i r
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
    {M : Type v} [AddCommGroup M] [DistribMulAction G M]
    {W : Type w} [AddCommGroup W] [Module (ZMod p) W] [DistribMulAction G W]
    {n : ℕ} (e : W ≃ₗ[ZMod p] (Fin n → ZMod p))
    (P : Patch G M) (S : List G) (θ : M →+ W)

variable [Module (ZMod p) M]

    (q : (M →ₗ[ZMod p] W) ≃ₗ[ZMod p] (Fin n → ZMod p))

def allTests : M →+ (Fin n → W) where
  toFun x i := probe S q i x
  map_zero' := funext (fun i => map_zero (probe S q i))
  map_add' x y := funext (fun i => map_add (probe S q i) x y)

def invisible (G : Type u) [Group G] (p : ℕ)
    (M W : Type*) [AddCommGroup M] [AddCommGroup W] [Module (ZMod p) M] [Module (ZMod p) W]
    [DistribMulAction G M] [DistribMulAction G W] : AddSubgroup M where
  carrier := {x | ∀ f : M →ₗ[ZMod p] W, Equivariant G f → f x = 0}
  zero_mem' f _ := map_zero f
  add_mem' a b f h := by rw [map_add,a _ h,b _ h,zero_add]
  neg_mem' a f h := by rw [map_neg,a _ h,neg_zero]

variable (gen : groupOf S = ⊤)

include gen

theorem tests_act (g : G) (x : M) : allTests S q (g • x) = g • allTests S q x :=
  funext fun i => acts S q gen i g x

theorem invisible_ker : (allTests S q).ker = invisible G p M W := by
  ext x
  rw [AddMonoidHom.mem_ker,funext_iff]
  exact common S q gen x

theorem no_choices {T : List G} (ok : groupOf T = ⊤) {d : ℕ}
    (f : (M →ₗ[ZMod p] W) ≃ₗ[ZMod p] (Fin d → ZMod p)) :
    (allTests S q).ker = (allTests T f).ker := by
  rw [invisible_ker S q gen,invisible_ker T f ok]

end QIso.Elimination
