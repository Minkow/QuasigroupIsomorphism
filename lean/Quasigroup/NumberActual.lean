import Quasigroup.NumberExit
import Quasigroup.NumberPrefixes

/-! Apply the numerical bounds to the finite target lists that the algorithm actually builds. -/
set_option autoImplicit false
namespace QIso.Numbering
open Finset Cluster
universe u v w i j s t
namespace Paper
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {U : Type w} [AddCommGroup U] {V : Type t} [AddCommGroup V]
  {p : ℕ} [Fact (Nat.Prime p)] [Module (ZMod p) V]
  {r n R : ℕ} (a : X ≃+ U) (b : Y ≃+ V) {B : Fin n → X →+ Y}
  {A : List (X →+ Y)} {S : Finset (U →+ V)}
attribute [local instance] Interpolate.homEq
variable [Fintype X] [Fintype U] [DecidableEq Y] [DecidableEq V]
variable {xs : List X} {ks : List (ZMod p)}
variable {I : Type i} (P : Finset I) (D : I → Finset (U →+ V))
variable {d T : ℕ} {η : ℝ}
  (h : Fits T d r η) (m : p ≤ 2^T)
  (z : P.card ≤ 2^prefixBits T) (small : A.toFinset.card ≤ 2^matrixBits T)
  (inputs : Fintype.card U ≤ 2^d)

include h z small

include m in
theorem singles (u : n ≤ r) (c : Fin n → ZMod p) :
    ((shortImages P D A.toFinset.card c (cutoff p d)).card : ℝ) < 2^(η*d) := by
  apply lt_of_le_of_lt _ (point_budget h m u)
  apply Nat.cast_le.mpr
  exact (short_count P D _ _ c).trans (Nat.mul_le_mul z
    (Nat.mul_le_mul (Nat.pow_le_pow_left small _) le_rfl))

include inputs in
theorem independent_lists :
    ((longImages P D p A.toFinset.card r).card : ℝ) < 2^(2*η*d*r) := by
  apply lt_of_le_of_lt _ (long_budget h)
  apply Nat.cast_le.mpr
  exact (long_count P D _ _).trans (Nat.mul_le_mul z
    (Nat.mul_le_mul inputs (Nat.pow_le_pow_left small _)))

omit z h in
theorem basis_lists (u : n < r) {k : I} (v : k ∈ retained P D A.toFinset.card) :
    (bases (ZMod p) R (D k) n).card ≤ (2^matrixBits T)^r := by
  refine (bases_count _ _ _).trans ?_
  rw [(mem_filter.mp v).2]
  exact (Nat.pow_le_pow_left small _).trans (Nat.pow_le_pow_right (by positivity) u.le)

end Paper
end QIso.Numbering

