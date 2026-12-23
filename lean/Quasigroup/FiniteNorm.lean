import Quasigroup.FormSolver
import Quasigroup.FiniteJacobson
import Quasigroup.BasisLayer

/-! Only the answer on the semisimple algebra and, in characteristic
two, affine answers on the successive layers are required. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence
open Glue Filtration DirectRadical
universe u v
variable {R : Type u} [Ring R] [StarRing R] {B : Type v} [Ring B] [StarRing B]

namespace FiniteNorm
variable [Finite R] {p : ℕ} [Fact p.Prime]

def levels (R : Type u) [Ring R] [Finite R] := (DirectRadical.length R).choose

theorem depth_bound (R : Type u) [Ring R] [Finite R] :
    levels R ≤ Nat.log2 (Nat.card R) := (DirectRadical.length R).choose_spec.2

theorem end_of_tower (R : Type u) [Ring R] [Finite R] :
    power (jac R) (levels R) = ⊥ := (DirectRadical.length R).choose_spec.1

omit [StarRing R] [Finite R] [Fact (Nat.Prime p)] in
theorem quotient_char (char : ∀ x : R, p • x = 0) (I : TwoSidedIdeal R) :
    ∀ x : RingAt I, p • x = 0 := by
  intro x
  obtain ⟨a,rfl⟩ := onto I x
  rw [← map_nsmul,char,map_zero]

abbrev AffineAt (R : Type u) [Ring R] [StarRing R] [Finite R] (n : ℕ) :=
  letI := adjoint _ (stable (jac R) jac_star (n+1))
  letI := adjoint _ (stable (jac R) jac_star n)
  (advance (jac R) jac_star n).Affine

abbrev Requests (R : Type u) [Ring R] [StarRing R] [Finite R] (p : ℕ) :=
  p = 2 → ∀ n < levels R, AffineAt R n

abbrev Residue (h : R) := LevelAnswer (jac R) jac_star h 0

def prepare (char : ∀ x : R, p • x = 0) (a : Requests R p) (h : R)
    (initial : Residue h) : NormInput h := by
  refine ⟨jac R,jac_star,levels R,end_of_tower R,initial,?_⟩
  intro n hn
  letI := adjoint _ (stable (jac R) jac_star (n+1))
  letI := adjoint _ (stable (jac R) jac_star n)
  letI : Finite (RingAt (power (jac R) (n+1))) :=
    Finite.of_surjective _ (onto (power (jac R) (n+1)))
  exact (advance (jac R) jac_star n).prepare (quotient_char char _) (fun eq => a eq n hn)

end FiniteNorm
end QIso.Congruence
