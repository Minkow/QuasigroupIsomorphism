import Quasigroup.JointFrameEntry

/-! An isolated entry and irreducibility identify the scalar field. In particular one need not know whether the small complement is nonzero. -/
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

variable {R} {s : Shape K} {L : W → W → K}

variable {b} (h : Preserves b R s L)

variable (roots : Roots b R s) (e : Over K R)
  (irr : ¬ Reducible (Q.preimage R) p Q.X) (many : 15 ≤ Fintype.card I)

include roots irr many in
theorem Roots.scalar (c : commuting R) : ∃ a : K, e.scaling a = c := by
  let P := chooseSix (show 6 ≤ Fintype.card I by omega)
  let z := front b (atom pos (P 2) 1)
  let y := front b (atom pos (P 1) 1)
  let t := row pos (P 2) (b (c.val z)).1
  have u := roots.entry c z (show P 0 ≠ P 1 from P.injective.ne (by decide))
    (show P 0 ≠ P 2 from P.injective.ne (by decide)) (P.injective.ne (by decide))
  have one : row pos (P 2) (b z).1 = 1 := by rw [show b z = _ from back b _,row_self]
  have w : y ≠ 0 := by
    intro h
    have a : row pos (P 1) (b y).1 = 1 := by rw [show b y = _ from back b _,row_self]
    rw [h,map_zero,Prod.fst_zero,map_zero] at a
    exact zero_ne_one a
  refine ⟨t,sub_eq_zero.mp (commuting.zero_of_kills irr _ w ?_)⟩
  rw [one] at u
  change t • y - c.val y = 0
  rw [sub_eq_zero]
  unfold y
  rw [u,←map_smul,atom_smul,mul_one]

def Roots.identification (pos : 0 < Q.a)
    (roots : Roots b R s) (irr : ¬ Reducible (Q.preimage R) p Q.X)
    (many : 15 ≤ Fintype.card I) : K ≃+* commuting R := by
  letI : Nontrivial Q.X := Module.finrank_pos_iff.mp pos
  exact RingEquiv.ofBijective e.scaling ⟨e.scaling.injective,roots.scalar e irr many⟩

end Frames

end QIso.Tensor.Problem
