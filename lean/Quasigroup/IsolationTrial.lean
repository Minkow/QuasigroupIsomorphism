import Quasigroup.IsolationScan

/-! A computable instantiation of the same assembler at small orders. The inner traversal enumerates the cut once and the final result is checked on the unrestricted group. -/
set_option autoImplicit false
namespace QIso.Isolation
open Subgroup Short Schreier Glue Shifts
universe u v w z
variable {G : Type u} [Group G] {W : Type u} [Group W] {π : G →* W}
    {H U : Subgroup G} {p l a b : ℕ}
variable {S : List G} {test : G → Bool} {member : G → List G → Bool}

variable [Finite G] {d : ℕ} {eq : G → Bool} (one : ∀ g, eq g = true ↔ g = 1)
    (size : Nat.card G ≤ d)

include one size in
theorem entire (gen : groupOf S = ⊤) : ∀ g, g ∈ tour eq S d := by
  have lim : Schreier.Small (groupOf S) (⊥ : Subgroup G) d := by
    refine by_values id size (fun x _ t _ e => ?_)
    rw [mem_bot,inv_mul_eq_one]
    exact e.symm
  have yes (g : G) : eq g = true ↔ g ∈ (⊥ : Subgroup G) := one g
  intro g
  obtain ⟨t,m,k⟩ := Gluing.Patch.covers_tour _ yes gen lim g
  rw [mem_bot,inv_mul_eq_one] at k
  exact k ▸ m

variable (q : Tour H b)

def localList (eq : G → Bool) (d : ℕ) := tour (fun g : H => eq g.val) q.keys d

include one size in
theorem full : ∀ g : H, g ∈ localList q eq d :=
  entire (eq := fun g : H => eq g.val)
    (fun g => (one g.val).trans ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩)
    ((Nat.card_le_card_of_injective _ H.subtype_injective).trans size) q.all

variable (D : Board G) (U : List D.X) (points : ∀ x, x ∈ U)
    (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)

def trial : D.Answer :=
  answer D (fun t => scan (restrictBoard H D t) U points (localList q eq d) (full one size q)) q ok

end QIso.Isolation

