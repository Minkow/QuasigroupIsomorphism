import Quasigroup.IsolationProjection

/-! The faithfulness input for a projection follows from an injective representation into the additive automorphisms of a small module. No extension field is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Isolation
open Subgroup Separation Cross
universe u v w z
variable {G : Type u} [Group G] {W : Type u} [Group W] {π : G →* W}
    {H U : Subgroup G} {p l a b : ℕ}

namespace Projection
variable {M : Type u} [AddCommGroup M]

def additiveAction {U : Type u} [Group U] (ρ : U →* AddAut M) : Rep U M :=
  MonoidHom.toHomUnits {
    toFun x := (ρ x).toAddMonoidHom
    map_one' := by rw [map_one]; rfl
    map_mul' x y := by rw [map_mul]; rfl }

theorem additive_faithful {U : Type u} [Group U] {ρ : U →* AddAut M}
    (hf : Function.Injective ρ) : Function.Injective (additiveAction ρ) := by
  intro x y e
  apply hf
  apply AddEquiv.ext
  intro z
  exact congrArg (fun f : (AddMonoid.End M)ˣ => f.val z) e

theorem visible [Finite M] (B : Projection G W) (ρ : B.X →* AddAut M)
    (faith : Function.Injective ρ) (exp : ∀ x : M, l • x = 0) (size : Nat.card M ≤ 2^a) :
    B.Visible l a :=
  ⟨M,inferInstance,inferInstance,⟨exp,size⟩,additiveAction ρ,additive_faithful faith⟩

end Projection

end QIso.Isolation

