import Quasigroup.SmallMoveOrbit

/-! Read the index of the pointwise stabilizer by a succession of bounded orbit computations. No ambient group enumeration occurs. -/
set_option autoImplicit false
namespace QIso.SmallMove
open Subgroup Short Schreier Glue
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X]
    {T S : List G} {U : List X} {b : ℕ}

def number (member : G → List G → Bool) (b : ℕ) : List G → List X → ℕ
  | _, [] => 1
  | S, x::U =>
    let P := advance member b S x
    number member b P.2 U * P.1

def Orbits (G : Type u) [Group G] {X : Type v} [MulAction G X] (U : List X) (b : ℕ) :=
  ∀ x ∈ U, Nat.card (MulAction.orbit G x) ≤ b

omit [DecidableEq X] in
theorem all_orbits (G : Type u) [Group G] [MulAction G X] [Finite X]
    (h : Nat.card X ≤ b) (U : List X) : Orbits G U b := by
  intro x _
  exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans h

variable [Finite G] {member : G → List G → Bool}
    (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)
include ok

theorem price (room : Orbits G U b) {K : Subgroup G}
    (test : ∀ g, g ∈ K ↔ g ∈ groupOf S ∧ ∀ x ∈ U, g • x = x) :
    Nat.card K * number member b S U = Nat.card (groupOf S) := by
  induction U generalizing S with
  | nil =>
    have e : K = groupOf S := Subgroup.ext (fun g => by simpa using test g)
    rw [number,mul_one,e]
  | cons x U ih =>
    have here := room x List.mem_cons_self
    have later : Orbits G U b := fun y m => room y (List.mem_cons_of_mem x m)
    rw [number,←mul_assoc]
    refine (congrArg (fun a => a * (advance member b S x).1) (ih
      (S := (advance member b S x).2) later ?_)).trans (factor here ok S)
    intro g
    rw [step here ok, Subgroup.mem_inf, test]
    change _ ↔ (g ∈ groupOf S ∧ g • x = x) ∧ _
    simp only [List.forall_mem_cons, and_assoc]

theorem measure (room : Orbits G U b) (base : Sims.Base (⊤ : Subgroup G) U) (S : List G) :
    number member b S U = Nat.card (groupOf S) := by
  have e : ∀ g, g ∈ (⊥ : Subgroup G) ↔ g ∈ groupOf S ∧ ∀ x ∈ U, g • x = x := by
    intro g
    rw [Subgroup.mem_bot]
    exact ⟨fun h => h.symm ▸ ⟨one_mem _,fun x _ => one_smul _ _⟩,
      fun h => base _ (mem_top _) h.2⟩
  simpa using price ok room e

omit ok in
theorem order [Finite X] (degree : Nat.card X ≤ b)
    (base : Sims.Base (⊤ : Subgroup G) U) (S : List G) :
    number (Sims.member U b) b S U = Nat.card (groupOf S) :=
  measure (Sims.decides degree base) (all_orbits G degree U) base S

end QIso.SmallMove

