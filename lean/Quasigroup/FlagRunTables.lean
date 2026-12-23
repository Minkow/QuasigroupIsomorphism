import Quasigroup.FlagRunResult

/-! Apply the search to a joint coloring of every table, allowing repeated signed types, multiple tables of the same shape, and different output alphabets. The empty family is allowed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagRun
open Carry Wiring Shifts FlagFrame FlagShear Short Schreier Glue
universe u v w z
variable {I : Type v} {A : I → Axis.{u}} {X : Type (max u v)} {Z : Type z}
    [MulAction (Changes A) X] [Fintype X] {d n m T a : ℕ} {η τ : ℝ}
variable [Fintype I]
open Wiring.Copies
attribute [local instance] DiagonalAction.onPoints DiagonalAction.enumeration
variable {R : Type w} (K : R → Pattern I a) {C : R → Type z}
    (F G : Family A K C)

omit [Fintype I] in
theorem matches_iff (g : Changes A) :
    ScalarOrbit.Matches (colors A K F) (colors A K G) g ↔ agrees A K F G g :=
  (Iff.trans (forall_congr' fun _ => eq_comm) (expands A K F G g).symm)

theorem population (h : Nat.card (Tuple A) ≤ 2^d) (arity : a+1 ≤ size d) :
    Nat.card (Points A a) ≤ 2^(d*(2*size d)) := by
  rw [Copies.volume,pow_mul 2 d]
  exact (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (by positivity)
    (Nat.mul_le_mul_left 2 arity))

abbrev SearchPlan (d n : ℕ) :=
  Plan A (colors A K F) (colors A K G) (configure d n (size d))

theorem tables (h : Room d (size d)) (sq : Squarefree n)
    (div : ∀ i, (A i).p ∣ n) (base : n ≤ 2^size d)
    (rows : Fintype.card I ≤ size d) (total : Nat.card (Tuple A) ≤ 2^d)
    (arity : a+1 ≤ size d) :
    ∃ P : SearchPlan K F G d n, ∀ D : P.Data,
      Result A d (agrees A K F G) (agrees A K F F) (P.tree D (start A)) (P.answer D (start A)) := by
  have r := h.ready sq div base rows total (population total arity)
  refine ⟨plan r _ _,fun D => ?_⟩
  exact (specification h r _ D).replace (matches_iff K F G) (matches_iff K F F)

end QIso.FlagRun

