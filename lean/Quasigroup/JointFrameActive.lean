import Quasigroup.JointFrameSlot
import Quasigroup.JointActive

/-! In high rank, up to six omitted field coordinates still leave fifteen hyperbolic pairs. The subgroup fixes the complement pointwise. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

variable {Q} {R : Subgroup Q.Marginal} {H : Subgroup Q.Marginal}
local notation "Lin" => Module.End

namespace Frames
open Invariants Parabolic Parabolic.Side Signed
variable {K : Type v} [Field K] [Module K Q.X]
  {I : Type v} [Fintype I] [DecidableEq I] {W : Type v} [AddCommGroup W] [Module K W]
  (R : Subgroup Q.Marginal) (b : Q.X ≃ₗ[K] V I K × W)
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 125000

variable [FiniteDimensional K W]

omit [DecidableEq I] in
include b in
theorem count :
    finrank K Q.X = 2 * Fintype.card I + finrank K W := by
  rw [b.finrank_eq,finrank_prod,finrank_prod,finrank_pi,two_mul]

variable [Finite K] [Module (ZMod p) K]

omit [DecidableEq I] [FiniteDimensional K W] in
include b in
theorem half : halfRank p I K ≤ Q.a := by
  letI : FiniteDimensional (ZMod p) K := Module.Finite.of_finite
  let u := ((front b).comp (LinearMap.inl K (I → K) (I → K))).toAddMonoidHom.toZModLinearMap p
  have d : Function.Injective u := by
    intro v w h
    exact congrArg Prod.fst (congrArg Prod.fst (b.symm.injective h))
  rw [←half_pi]
  exact LinearMap.finrank_le_finrank_of_injective d

variable {b} (A : Q.Anchor) (e : Over K A.R) (f : Q.Fits m) (hi : 40*m ≤ k)
  (big : p^(k-5*m) < Nat.card A.R) (few : finrank K W ≤ 6)

omit [DecidableEq I] [Module (ZMod p) K] [Finite K] in
include e b f hi big few in
theorem pairs_left : 15 ≤ Fintype.card I := by
  by_contra! t
  have h : finrank K Q.X ≤ 35 := by rw [count b]; omega
  have a := (order_bound e).trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (Nat.mul_le_mul f.1 h))
  exact big.not_ge (a.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)))

variable [CharP K p] {s : Shape K} {L : W → W → K}
  (h : Preserves b A.R s L) (r : Roots b A.R s)

def activate (f : Q.Fits m) (hi : 40*m ≤ k) (big : p^(k-5*m) < Nat.card A.R)
    (few : finrank K W ≤ 6) (cost : finrank K W ≤ c) : A.Active m c := by
  have a := pairs_left (b := b) A e f hi big few
  have d := (half b (p := p)).trans f.1
  refine ⟨keep A.R b,?_,test b,correct b e,axis h r a d,slot h r a d⟩
  apply (price b e).trans
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card,ZMod.card,
    ←pow_mul,mul_comm c]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.mul_le_mul f.1 cost)
end Frames

end QIso.Tensor.Problem
