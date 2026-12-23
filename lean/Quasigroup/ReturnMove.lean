import Quasigroup.ReturnSets
import Quasigroup.EnergyRename

/-! Transport all computed sum sets and both families of fibers. A single new element suffices to name a fiber on either side. -/
set_option autoImplicit false
namespace QIso.Returns
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A B : Finset X) (K : ℕ) {W l d p s : ℕ}

variable {A B} {C D : Finset Y} {e : X ≃+ Y}
  (a : carries e.toEquiv A C) (b : carries e.toEquiv B D)

include a b in
omit [Fintype X] [Fintype Y] in
theorem first_move (x : X) : carries e.toEquiv (first A B x) (first C D (e x)) := by
  apply a.filter
  intro y
  change e x - e y ∈ D ↔ _
  rw [← map_sub]
  exact b _

include a b in
omit [Fintype X] [Fintype Y] in
theorem first_size (x : X) : (first C D (e x)).card = (first A B x).card :=
  Nat.cast_injective (R := ℝ) (first_move a b x).size

include a b in
theorem rare_move : carries e.toEquiv (rareSum A B K) (rareSum C D K) := by
  intro x
  rw [in_rare,in_rare,show e.toEquiv x=e x from rfl,first_size a b]

include a b in
theorem hot_move : carries e.toEquiv (hot A B K) (hot C D K) := by
  intro x
  rw [in_hot,in_hot,show e.toEquiv x=e x from rfl,first_size a b]

include a b in
theorem second_move (x : X) :
    carries e.toEquiv (second A B K x) (second C D K (e x)) := by
  apply a.filter
  intro y
  change e x + e y ∈ hot C D K ↔ _
  rw [← map_add]
  exact hot_move K a b _

include a b in
theorem keep_move : carries e.toEquiv (keep A B K) (keep C D K) := by
  apply b.filter
  intro x
  have u : (second C D K (e x)).card = (second A B K x).card :=
    Nat.cast_injective (R := ℝ) (second_move K a b x).size
  rw [show e.toEquiv x=e x from rfl,u]

include a in
theorem sums_move (s : ℕ) : carries e.toEquiv (sumsAt A K s) (sumsAt C K s) := by
  induction s with
  | zero => intro x; simp [sumsAt]
  | succ s ih => exact rare_move K a ih

end QIso.Returns

