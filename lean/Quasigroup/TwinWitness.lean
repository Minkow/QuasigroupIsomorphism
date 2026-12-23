import Quasigroup.TwinAxis

/-! The two opposite Levi shears on two positions do not commute,
even over the prime field of order two. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Twins
open Subgroup Moving Signed Parabolic Parabolic.Side Detection Tensor
universe u v w t i j
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {R : Subgroup A} {S : Subgroup B} {p : ℕ} [Fact p.Prime] {m n L k : ℕ}
  {X : Type t} [AddCommGroup X] [Module (ZMod p) X]
  {Y : Type j} [AddCommGroup Y] [Module (ZMod p) Y]

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 620000

theorem shear_ne {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (s : Shape K) {a b : I} (h : a ≠ b) :
    step s pos a b 1 * step s pos b a 1 ≠ step s pos b a 1 * step s pos a b 1 := by
  intro v
  have d := congrArg (fun f : Parabolic.A I K =>
    row pos a (f (atom pos a 1))) v
  dsimp only at d
  rw [prod_apply,prod_apply,step_hit,step_miss _ _ h,step_hit,step_miss _ _ h,
    step_hit,row_self,row_away _ _ h.symm] at d
  simp at d

theorem Axis.nonabelian (C : Axis p A m) : Diagonal.Nonabelian A := by
  letI : DistribMulAction A (V C.I C.K) := C.action
  let P := chooseSix (show 6 ≤ Fintype.card C.I by have := C.size; omega)
  have h : P 0 ≠ P 1 := P.injective.ne (by decide)
  obtain ⟨a,_,ea⟩ := C.roots pos (opp pos) (Or.inr rfl) _ trivial _ trivial h
    (weight C.shape (opp pos) 1)
  obtain ⟨b,_,eb⟩ := C.roots pos (opp pos) (Or.inr rfl) _ trivial _ trivial h.symm
    (weight C.shape (opp pos) 1)
  refine ⟨a,b,fun e => shear_ne C.shape h ?_⟩
  have d := congrArg (acts (V C.I C.K)) e
  rw [map_mul,map_mul,ea,eb] at d
  exact d

end QIso.Twins
