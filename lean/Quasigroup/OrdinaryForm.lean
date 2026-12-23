import Quasigroup.OrdinaryLinear

/-! No invariant vector survives the displayed linear subgroup. This
also works for any prime-field dual copy. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w
variable {K : Type u} [Field K] {I : Type v}
  {G : Type w} [Group G] [DistribMulAction G (V I K)] {g h : G} {x y : V I K}

variable [DecidableEq I] [Fintype I] {a i j : I} {s : Shape K}
namespace Frame
variable (B : Frame (I := I) s G)

open Module Parity

open Separation
variable [Finite K] [Finite G] {p : ℕ} [Fact p.Prime] [CharP K p]
  (q : Quadratic (I := I) s G)
  (per : p = 2 → s.Skew → Perfect (⊤ : Subgroup G))

open BlockTest Gluing Gluing.Patch Tensor
open scoped TensorProduct
attribute [local instance] contra Tensor.diagonal
variable [Module (ZMod p) K] (large : 9 ≤ Fintype.card I)

open Ordinary
include B large

omit [Finite G] [CharP K p] in
theorem fixed_zero (one : ∃ ψ : K →+ ZMod p, ψ 1 = 1) (v : V I K)
    (h : ∀ g : G, g • v = v) : v = 0 := by
  obtain ⟨ψ,hψ⟩ := one
  apply Prod.ext
  · apply Ordinary.vector_zero large
    intro g
    change g.val *ᵥ v.1 = v.1
    rw [←B.first,h]
  apply (s.second (I := I) hψ).injective
  change _ = s.second hψ (0 : I → K)
  rw [map_zero]
  refine functional_zero large _ ?_
  intro g
  rw [← B.second_leg,h]

include q per in
theorem active_copy {X : Type*} [AddCommGroup X] [DistribMulAction G X] (T : Copy p G I K X) :
    Active G X := by
  have h : Active G (V I K) :=
    ⟨B.natural q per large,B.fixed_zero large (SmallIndex.coordinate p K)⟩
  exact h.transfer (B.orient T)

end Frame
end QIso.Parabolic
