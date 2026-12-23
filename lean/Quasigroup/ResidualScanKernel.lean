import Quasigroup.ResidualScanRestrict

/-! The common kernel of the restricted images embeds into the old common kernel. The bound on its order and its solubility pass down simultaneously. -/
set_option autoImplicit false
namespace QIso.ResidualScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
open FlagScan Finest SmallMove PrimeCuts
universe u v
variable {G J : Type u} [Group G] [Group J] {I : Type u}
    (D : I → Input G) (f : J →* G)
set_option synthInstance.maxHeartbeats 145000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 950000

def into : start (restrict D f) →* start D :=
  (f.comp (start (restrict D f)).subtype).codRestrict (start D) (fun x => by
    exact (congrArg (fun K : Subgroup J => x.val ∈ K) (kernel D f)).mp x.property)

variable (inj : Function.Injective f)
include inj

theorem embeds : Function.Injective (into D f) :=
  fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))

theorem sol (old : IsSolvable (start D)) : IsSolvable (start (restrict D f)) :=
  solvable_of_solvable_injective (embeds D f inj)

theorem count [Finite G] : Nat.card (start (restrict D f)) ≤ Nat.card (start D) :=
  Nat.card_le_card_of_injective _ (embeds D f inj)

theorem degree [Finite G] : Nat.card J ≤ Nat.card G :=
  Nat.card_le_card_of_injective _ inj

def decks (R : ∀ i, Deck (D i).V) : ∀ i, Deck ((restrict D f) i).V := R

end QIso.ResidualScan

