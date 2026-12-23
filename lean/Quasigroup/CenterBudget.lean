import Quasigroup.FixedCenter

/-! Exact basis length and a bound on all products attempted by
the central idempotent search, including discarded products. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CentralSplit
open Module
universe u v
variable (F : Type u) [Field F] [Finite F] {A : Type v} [Ring A] [Algebra F A] [Finite A]

abbrev C (F A : Type*) [Field F] [Ring A] [Algebra F A] := ↥(Subalgebra.center F A)

def attempts {B : Type v} [CommRing B] [Algebra F B] : List (fixed F B) → ℕ
  | [] => 0
  | _::l => attempts l + (pieces F l).card * Nat.card F

namespace Shape
variable (D : Shape A)

omit [Finite A] in
theorem rank_eq :
    finrank F (fixed F (C F A)) = D.n := by
  rw [fixed_dimension F (D.points F) (D.faithful F) (D.spots F),Fintype.card_fin]

theorem length_eq : (tests F (C F A)).length = D.n := by
  rw [tests,List.length_map,Finset.length_toList,Finset.card_univ,Fintype.card_fin,D.rank_eq F]

theorem components_bound : D.n ≤ finrank F A := by
  letI : FiniteDimensional F A := Module.Finite.of_finite
  letI : FiniteDimensional F (C F A) := Module.Finite.of_finite
  rw [← D.rank_eq F]
  refine (fixed F (C F A)).finrank_le.trans ?_
  exact LinearMap.finrank_le_finrank_of_injective
    (f := (Subalgebra.center F A).val.toLinearMap) Subtype.val_injective

omit [Finite A] in
theorem total (l : List (fixed F (C F A))) :
    attempts F l ≤ l.length * (D.n * Nat.card F) := by
  induction l with
  | nil => simp [attempts]
  | cons x l ih =>
    rw [attempts,List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ (D.list_bound F l))

include D in
theorem full : attempts F (tests F (C F A)) ≤ finrank F A ^ 2 * Nat.card F := by
  have t := D.total F (tests F (C F A))
  rw [D.length_eq F,← mul_assoc,← sq] at t
  exact t.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (D.components_bound F) _))

end Shape
end QIso.CentralSplit
