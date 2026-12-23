import Quasigroup.AxisAction

/-! Identify the two polynomials on the natural representation.
The inverse rotation kills the chosen orientation on the entire
module. -/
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

variable {a b : Shape} {s t : G}

namespace Axis
variable (S : Axis K B i a s)
include S

theorem powers (x : B i) (n : ℕ) :
    (linear (Blocks B) s ^ n) (Pi.single i x) = Pi.single i ((S.A^n) x) := by
  rw [power_linear]
  induction n with
  | zero => rw [pow_zero,pow_zero,one_smul,End.one_apply]
  | succ n ih => rw [pow_succ',pow_succ',mul_smul,ih,S.on_single,End.mul_apply]

theorem single_law (x : B i) :
    a.forward (linear (Blocks B) s) (Pi.single i x) = 0 ∧
    project a s (Blocks B) (Pi.single i x) = Pi.single i x := by
  let l : AddMonoid.End (Blocks B) →+ Blocks B := AddMonoidHom.eval (Pi.single i x)
  let r : End K (B i) →+ Blocks B :=
    (AddMonoidHom.single B i).comp
      (AddMonoidHom.mk' (fun F => F x) (fun _ _ => rfl))
  have eq (n : ℕ) : l (linear (Blocks B) s ^ n) = r (S.A^n) := S.powers x n
  have f := a.forward_equal l r eq
  have k := a.keep_equal l r eq
  rw [S.ann,map_zero] at f
  rw [a.keep_forward S.ann] at k
  exact ⟨f,k⟩

theorem single_inv (x : B i) :
    project a s⁻¹ (Blocks B) (Pi.single i x) = 0 := by
  have e : linear (Blocks B) s⁻¹ * linear (Blocks B) s = 1 :=
    DFunLike.ext _ _ (fun v => inv_smul_smul s v)
  unfold project Shape.keep
  rw [a.reciprocal _ e]
  let U := linear (Blocks B) s⁻¹
  change (1+a.forward U) ((a.right U) ((U ^ a.size)
    (a.forward (linear (Blocks B) s) (Pi.single i x)))) = 0
  rw [(S.single_law x).1,map_zero,map_zero,map_zero]

theorem natural (x : Blocks B) :
    project a s (Blocks B) x = Pi.single i (x i) := by
  have h := drop a (S.split x)
  rw [map_sub,(S.single_law _).2] at h
  exact sub_eq_zero.mp h

theorem natural_inv (x : Blocks B) :
    project a s⁻¹ (Blocks B) x = 0 := by
  have h := drop a (inv_smul_eq_iff.mpr (S.split x).symm)
  rwa [map_sub,S.single_inv,sub_zero] at h

end Axis
end QIso.BlockTest
