import Quasigroup.DetectorBound
import Quasigroup.RowTensor

/-! Dimensions of the first two word spaces over the original prime field. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Detector
open Gluing Tensor AxisSteps
universe u v w t i j
variable {H : Type u} [Group H]
    {V : Type v} [AddCommGroup V] [DistribMulAction H V]
    {X : Type w} [AddCommGroup X] [DistribMulAction H X]
    {W : Type t} [AddCommGroup W] [DistribMulAction H W]
    {R : Section H V X} {D E : AddSubgroup V} {B : AddSubgroup W}
set_option maxHeartbeats 720000

variable {A : Type i} [AddCommGroup A] [DistribMulAction H A] {p : ℕ} [Fact p.Prime]

attribute [local instance high] both mapsSMul
variable {M : AddSubgroup (A →+ V)} {L : Section H (A →+ V) X}

variable {I : Type j} {N : I → Space.{u,i} p H} {n : ℕ}

open scoped TensorProduct
open Module BlockTest
attribute [local instance] contra diagonal
variable {m : ℕ}
set_option maxHeartbeats 1040000

theorem rank_arrow (a b : Space.{u,i} p H) :
    finrank (ZMod p) (arrow a b).U =
      finrank (ZMod p) a.U * finrank (ZMod p) b.U := by
  letI : FiniteDimensional (ZMod p) a.U := Module.Finite.of_finite
  exact (linearize p a.U b.U).finrank_eq.trans (finrank_linearMap _ _ _ _)

theorem rank_line : finrank (ZMod p) (line.{u,i} p H).U = 1 :=
  (ULift.moduleEquiv (R := ZMod p) (M := ZMod p)).finrank_eq.trans (finrank_self _)

theorem rank_one (N : I → Space.{u,i} p H) (a : I) :
    finrank (ZMod p) (word N [a]).U = finrank (ZMod p) (N a).U := by
  rw [word,word,rank_arrow,rank_line,mul_one]

theorem rank_dual (a : Space.{u,i} p H) :
    finrank (ZMod p) (Covector p a.U) = finrank (ZMod p) a.U := by
  letI : FiniteDimensional (ZMod p) a.U := Module.Finite.of_finite
  rw [(linearize p a.U (ZMod p)).finrank_eq,finrank_linearMap,finrank_self,mul_one]

theorem small (a : Space.{u,i} p H) (R : Section H a.U X)
    (h : finrank (ZMod p) a.U ≤ m) : Nat.card X ≤ p^m := by
  letI : FiniteDimensional (ZMod p) a.U := Module.Finite.of_finite
  apply R.size.trans
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos h

end QIso.Detector

