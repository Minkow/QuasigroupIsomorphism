import Quasigroup.CoverComponent

/-! The local kernel embeds into the original soluble kernel and its
class transfers to the radical subgroup in the pullback. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

namespace Cover
variable {ι : Type u} {C W : ι → Type u} [∀ i, Group (C i)] [∀ i, Group (W i)]
    (π : G →* ∀ i, C i) (z : ∀ i, W i →* C i)

variable [Finite G] [Fintype ι] [∀ i, Finite (W i)]

variable (sur : Function.Surjective π) (perf : ∀ i, Perfect (⊤ : Subgroup (W i)))

def returnMap (sur : Function.Surjective π) (perf : ∀ i, Perfect (⊤ : Subgroup (W i)))
    (i : ι) : (localMap π z i).ker →* π.ker :=
  (((back π z).comp (localGroup π z i).subtype).comp
    (localMap π z i).ker.subtype).codRestrict π.ker (by
      intro x
      exact (lower π z (stage π z) i
        ⟨x.val.val,in_axis π z sur perf i x.property,rfl⟩).2)

include sur perf

omit [Finite G] [Fintype ι] [∀ i, Finite (W i)] in
theorem return_injective (i : ι) : Function.Injective (returnMap π z sur perf i) := by
  intro x y e
  let f : (localMap π z i).ker → radical π z i :=
    fun a => ⟨a.val.val,in_axis π z sur perf i a.property⟩
  have q : f x = f y := inject π z (stage π z) i
    (congrArg (fun v : π.ker => v.val) e)
  exact Subtype.ext (Subtype.ext (congrArg (fun v : radical π z i => v.val) q))

omit [Finite G] [Fintype ι] [∀ i, Finite (W i)] in
theorem local_soluble [IsSolvable π.ker] (i : ι) : IsSolvable (localMap π z i).ker :=
  solvable_of_solvable_injective (return_injective π z sur perf i)

omit [Fintype ι] [∀ i, Finite (W i)] in
theorem local_size (i : ι) : Nat.card (localMap π z i).ker ≤ Nat.card G :=
  (Nat.card_le_card_of_injective _ (return_injective π z sur perf i)).trans
    (Nat.card_le_card_of_injective _ Subtype.val_injective)

omit [Finite G] [Fintype ι] [∀ i, Finite (W i)] in
theorem return_class (i : ι) {b : ℕ} (cl : ClassLE (localMap π z i).ker b) :
    ClassLE (radical π z i) b := by
  rw [←kernel_image π z sur perf]
  exact mapped _ cl

omit [Finite G] [Fintype ι] [∀ i, Finite (W i)] in
theorem return_prime (i : ι) {p : ℕ} (pg : IsPGroup p (localMap π z i).ker) :
    IsPGroup p (radical π z i) := by
  rw [←kernel_image π z sur perf]
  exact pg.map _

end Cover
end QIso.Separation
