import Quasigroup.FormCohomology
import Quasigroup.TrivialTensor

/-! One nontrivial slot suffices when the other is fixed. Passing to
coordinate rows proves both vanishing assertions. -/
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

structure Active (G X : Type*) [Group G] [AddCommGroup X] [DistribMulAction G X] : Prop where
  h1 : HOneZero G X
  h0 : ∀ x : X, (∀ g : G, g • x = x) → x = 0

theorem Active.pull (h : Active G Y) (e : X ≃+ Y) (law : ∀ (g : G) x, e (g • x) = g • e x) :
    Active G X := by
  refine ⟨h.h1.pull e law,fun x f => e.injective ?_⟩
  rw [map_zero]
  exact h.h0 _ (fun g => by rw [←law,f])

theorem Active.transfer {H : Type t} [Group H] {W : Type r} [AddCommGroup W]
    [DistribMulAction H W] {σ : H ≃* G} (h : Active H W) (T : Change σ X W) :
    Active G X := by
  refine ⟨T.pull h.h1,fun x f => T.e.injective ?_⟩
  rw [map_zero]
  exact h.h0 _ (fun a => by rw [←T.law,f])

variable [Module (ZMod p) X] [Module (ZMod p) Y]

theorem Active.exchange (h : Active G (X ⊗[ZMod p] Y)) : Active G (Y ⊗[ZMod p] X) :=
  h.pull (TensorProduct.comm _ _ _).toAddEquiv Tensor.swap_eq

theorem Active.rows [Finite X] (h : Active G Y) (fix : ∀ (g : G) (x : X), g • x = x) :
    Active G (X ⊗[ZMod p] Y) := by
  letI : FiniteDimensional (ZMod p) X := Module.Finite.of_finite
  let J := Fin (Module.finrank (ZMod p) X)
  have t : Active G (J → Y) := by
    refine ⟨HOneZero.product (U := fun _ : J => Y) (fun _ => h.h1),?_⟩
    intro y f
    exact funext (fun j => h.h0 (y j) (fun g => congrFun (f g) j))
  exact t.pull (Tensor.rows p X Y).toAddEquiv (fun g v => funext (row_acts fix g v))

end QIso.Ordinary
