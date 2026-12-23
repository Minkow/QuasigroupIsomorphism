import Quasigroup.FibreSizeFactors

/-! Charge the root options of each simple component to distinct simple-factor elements. A closed path can discard options, so no surjectivity assumption is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreSize
open Glue Active Equiv
universe u
variable {G H Z : Type u} [Group G] [Group H] [Group Z]
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19000
open Finset
variable {I J : Type u} {K : I → Type u} [∀ i, Group (K i)] {strip : J → Finset I}
  {A : System K strip} (F : SimpleBuild K)
variable [Fintype I] [Nonempty J] (h : A.Full)

def point : F.Menu h → Σ i : F.Index, F.Factor i :=
  Sigma.map (fun q : F.Blocks h => q.out) (fun _ z => z.val)

theorem menu : Nat.card (F.Menu h) ≤ ∑ i, Nat.card (K i) := by
  have t : Function.Injective (fun q : F.Blocks h => q.out) :=
    Function.LeftInverse.injective (f := fun q : F.Blocks h => q.out)
      (g := (F.network h 1).part) (F.network h 1).out
  have inj : Function.Injective (point F h) :=
    t.sigma_map (fun _ => Subtype.val_injective)
  exact (Nat.card_le_card_of_injective _ inj).trans (all_factors F)

variable {π : H →* G} (D : Extension K π)

theorem moves : (F.changes h D).ncard ≤ ∑ i, Nat.card (K i) := by
  unfold SimpleBuild.changes
  refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
  rw [←Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_surjective (Set.rangeFactorization (F.single h))
    Set.rangeFactorization_surjective).trans (menu F h)
end QIso.FibreSize

