import Quasigroup.TameFamily
import Quasigroup.AxisShear
import Quasigroup.FilterQuotient

/-! A family of block rotations and a common reduction of
cocycles to their values on the elementary rectangles. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest
open Gluing Module
universe u v w d
variable {I : Type v} {B : I → Type w} [∀ i, AddCommGroup (B i)]
  {i j k l : I}

open Gluing.Patch
variable {K : Type d} [Field K] [∀ i, Module K (B i)] {G : Type u} [Group G]
    [DistribMulAction G (Blocks B)]

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [DistribMulAction G M]

structure Rotations (p : ℕ) (K : Type d) [Field K] (B : I → Type w) [∀ i, AddCommGroup (B i)]
    [∀ i, Module K (B i)] (G : Type u) [Group G] [DistribMulAction G (Blocks B)] where
  shape : I → Shape
  s : I → G
  axis : ∀ i, Axis K B i (shape i) (s i)
  ord : ∀ i, p.Coprime (orderOf (s i))

def primeSpace (p : ℕ) (K V : Type*) [Field K] [CharP K p] [AddCommGroup V] [Module K V] :
    Module (ZMod p) V := AddCommGroup.zmodModule (by
  intro x
  rw [←Nat.cast_smul_eq_nsmul K,CharP.cast_eq_zero K p,zero_smul])

namespace Rotations
variable (F : Rotations p K B G) (R : Roots K B G) (P : Patch G M)

include R in
omit [Fact p.Prime] in
theorem commute (i j : I) : Commute (F.s i) (F.s j) := by
  by_cases h : i = j
  · subst j
    exact Commute.refl _
  exact (F.axis i).commutes R h (F.axis j)

variable [vec : Module (ZMod p) M] [Finite M] [Finite G] [char : CharP K p]

include R vec in
omit [Finite M] char in
theorem normalize (rest : ∀ Q : Patch G M, (∀ i, Q.error (F.s i) = 0) → Q.Principal) :
    P.Principal := P.normalize_family (F.commute R) F.ord rest

def test (i j : I) (M : Type*) [AddCommGroup M] [DistribMulAction G M] : AddMonoid.End M :=
  project (F.shape i) (F.s i) M * project (F.shape j) (F.s j)⁻¹ M

include R vec char in
theorem no_pair (null : ∀ i j, i ≠ j → ∀ x : M, F.test i j M x = 0) : P.Principal := by
  apply F.normalize R P
  intro Q zero
  apply Q.all_zero
  apply R.gen
  intro i j h X
  letI := primeSpace p K (B j →ₗ[K] B i)
  have e : Q.error (F.s j)⁻¹ = 0 := by rw [Q.inverse,zero,smul_zero,neg_zero]
  exact Shear.kill (p := p) Q ((F.axis i).shear (F.axis j) R h) (zero _) e (null i j h) X

include R vec char in
theorem no_quotient {V : Type*} [AddCommGroup V] [DistribMulAction G V]
    (D : Tensor.Section G V M)
    (null : ∀ i j, i ≠ j → ∀ x : V, F.test i j V x = 0) : P.Principal :=
  F.no_pair R P (fun i j h => transfer_zero D (a := F.shape i) (b := F.shape j)
      (s := F.s i) (t := (F.s j)⁻¹) (null i j h))

end Rotations
end QIso.BlockTest
