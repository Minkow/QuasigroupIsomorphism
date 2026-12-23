import Quasigroup.SiftTests

/-! Construct a strong generating list using a bounded number of
passes. No order, stabilizer or subgroup membership operation is
used as a primitive. -/
set_option autoImplicit false
namespace QIso.Sims
open Short Schreier
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X]
    {S T : List G} {H : Subgroup G} {U : List X} {x : X} {g r : G}

def completeTable (U : List X) (S : List G) : ℕ → List G → List G
  | 0, T => T
  | n+1, T =>
    match failure U S T with
    | none => T
    | some r => completeTable U S n (r::T)

def table (U : List X) (b : ℕ) (S : List G) := completeTable U S (U.length*b) []

def member (U : List X) (b : ℕ) (g : G) (S : List G) :=
  (sift U (table U b S) g).isNone

theorem length_aux (U : List X) (S T : List G) (n : ℕ) :
    (completeTable U S n T).length ≤ T.length + n := by
  induction n generalizing T with
  | zero => exact le_rfl
  | succ n ih =>
    rw [completeTable]
    cases h : failure U S T with
    | none => exact Nat.le_add_right _ _
    | some r =>
      have t := ih (r::T)
      rw [List.length_cons,add_assoc,add_comm 1] at t
      exact t

theorem length (U : List X) (b : ℕ) (S : List G) :
    (table U b S).length ≤ U.length*b :=
  (length_aux U S [] _).trans (Nat.zero_add _).le

variable [Finite X] {b : ℕ} (size : Nat.card X ≤ b)
    (base : Base (⊤ : Subgroup G) U)
include size base

theorem completion (n : ℕ) (le : groupOf T ≤ groupOf S)
    (amount : U.length*b ≤ score U T + n) :
    groupOf (completeTable U S n T) = groupOf S ∧ Closed U (completeTable U S n T) := by
  induction n generalizing T with
  | zero =>
    rw [completeTable]
    apply ready base le
    cases h : failure U S T with
    | none => rfl
    | some r =>
      have m := (maximum U (r::T)).trans (Nat.mul_le_mul_left _ size)
      have k := (insert le h).2
      omega
  | succ n ih =>
    rw [completeTable]
    cases h : failure U S T with
    | none => exact ready base le h
    | some r =>
      obtain ⟨k,p⟩ := insert le h
      exact ih k (by omega)

theorem built (S : List G) : groupOf (table U b S) = groupOf S ∧ Closed U (table U b S) :=
  completion size base _ ((Subgroup.closure_le _).mpr
    fun _ m => False.elim (List.not_mem_nil m)) (Nat.le_add_left _ _)

theorem decides (g : G) (S : List G) :
    member U b g S = true ↔ g ∈ groupOf S := by
  obtain ⟨e,h⟩ := built size base S
  rw [member,Option.isNone_iff_eq_none,member_iff base h,e]

end QIso.Sims
