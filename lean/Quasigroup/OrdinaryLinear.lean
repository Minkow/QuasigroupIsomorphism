import Quasigroup.OrdinaryActive

/-! Elementary transvections force both the invariant vectors and the
invariant additive functionals to be zero. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Ordinary
open Gluing Gluing.Patch BlockTest Tensor Separation
attribute [local instance] contra Tensor.diagonal
universe u v w t r i
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
    {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]

open Matrix Standard
attribute [local instance] naturalAction
variable {K : Type t} [Field K] {N : Type r} [DecidableEq N] [Fintype N]
    (large : 9 ≤ Fintype.card N)

theorem action {i j : N} (h : i ≠ j) (x : N → K) :
    move K h 1 • x = x + Pi.single i (x j) := by
  change transvection i j (1:K) *ᵥ x = _
  rw [transvection,add_mulVec,one_mulVec,single_mulVec,one_mul]
  rfl

include large

theorem vector_zero (x : N → K) (e : ∀ g : SpecialLinearGroup N K, g • x = x) :
    x = 0 := by
  funext j
  obtain ⟨i,h,_⟩ := Coefficient.pick4 (by omega) j j j j
  have t := e (move K h 1)
  rw [action,add_eq_left] at t
  simpa only [Pi.single_eq_same] using congrFun t i

theorem functional_zero (f : Covector p (N → K))
    (e : ∀ g : SpecialLinearGroup N K, g • f = f) : f = 0 := by
  have kill (i : N) (c : K) : f (Pi.single i c) = 0 := by
    obtain ⟨j,h,_⟩ := Coefficient.pick4 (by omega) i i i i
    have t := DFunLike.congr_fun (e (move K h.symm 1)⁻¹) (Pi.single j c)
    rw [contra_apply,inv_inv,action,Pi.single_eq_same,map_add,add_eq_left] at t
    exact t
  apply AddMonoidHom.ext
  intro x
  change f x = 0
  calc
    _ = f (∑ i, Pi.single i (x i)) := by rw [Finset.univ_sum_single]
    _ = 0 := by rw [map_sum]; exact Finset.sum_eq_zero (fun i _ => kill i _)

variable (p K) [Finite K] [CharP K p]

include p in
theorem vector : Active (SpecialLinearGroup N K) (N → K) := by
  letI := primeSpace p K K
  exact ⟨sl_natural p K large (Section.same _ _),vector_zero large⟩

theorem functional : Active (SpecialLinearGroup N K) (Covector p (N → K)) := by
  letI : Finite (Covector p (N → K)) :=
    Finite.of_injective (fun f => (f : (N → K) → ZMod p))
      (fun _ _ h => DFunLike.ext _ _ (congrFun h))
  exact ⟨sl_dual p K large (Section.same _ _),functional_zero large⟩

end QIso.Ordinary
