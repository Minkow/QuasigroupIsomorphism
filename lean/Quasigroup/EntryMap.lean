import Quasigroup.DiagonalFixed
import Quasigroup.DiagonalTransfer

/-! Apply the same bimodule retraction to all entries. The
difference between the original and its projection on the given
subspace is necessarily fixed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Coefficient
open Matrix
universe u v w
variable {K : Type u} [Field K] {E : Type v} [Ring E]
    {N : Type w} [Fintype N] [DecidableEq N]
    {U : AddSubgroup (Matrix N N E)} {ρ : K →+* E} {i j k l m : N} {x : E}

variable {p : ℕ} [Fact p.Prime]

theorem diff_add (A X Y : Matrix N N E) :
    diff A (X+Y) = diff A X + diff A Y := by
  simp only [diff,mul_add,add_mul]
  abel

theorem diff_sub (A X Y : Matrix N N E) :
    diff A (X-Y) = diff A X - diff A Y := by
  simp only [diff,mul_sub,sub_mul]
  abel

theorem diff_zero (A : Matrix N N E) : diff A 0 = 0 := by
  rw [diff,mul_zero,zero_mul,sub_zero,sub_zero]

namespace BimoduleMap
variable (f : BimoduleMap ρ (entries U))

def applyAll : Matrix N N E →+ Matrix N N E :=
  AddMonoidHom.mk' (fun Z => Z.map f.f) (fun X Y => Matrix.ext
    (fun i j => map_add f.f (X i j) (Y i j)))

omit [Fintype N] in
theorem apply_eq (Z : Matrix N N E) (i j : N) : f.applyAll Z i j = f.f (Z i j) := rfl

theorem apply_left (i j : N) (a : K) (Z : Matrix N N E) :
    f.applyAll (single i j (ρ a)*Z) = single i j (ρ a) * f.applyAll Z := by
  ext r s
  rw [apply_eq]
  by_cases h : r = i
  · subst r
    rw [single_mul_apply_same,single_mul_apply_same,f.left,apply_eq]
  rw [single_mul_apply_of_ne _ _ _ _ _ h,single_mul_apply_of_ne _ _ _ _ _ h,map_zero]

theorem apply_right (i j : N) (a : K) (Z : Matrix N N E) :
    f.applyAll (Z*single i j (ρ a)) = f.applyAll Z * single i j (ρ a) := by
  ext r s
  rw [apply_eq]
  by_cases h : s = j
  · subst s
    rw [mul_single_apply_same,mul_single_apply_same,f.right,apply_eq]
  rw [mul_single_apply_of_ne _ _ _ _ _ h,mul_single_apply_of_ne _ _ _ _ _ h,map_zero]

theorem apply_diff (i j : N) (a : K) (Z : Matrix N N E) :
    f.applyAll (diff (single i j (ρ a)) Z) = diff (single i j (ρ a)) (f.applyAll Z) := by
  rw [diff,diff,map_sub,map_sub,f.apply_left,f.apply_right,f.apply_right,f.apply_left]

variable (h : Closed ρ U) (big : 5 ≤ Fintype.card N)
include h big

theorem residue {Z : Matrix N N E} (t : Z ∈ U) : NoCross (Z-f.applyAll Z) := by
  intro i j ij
  rw [sub_apply,apply_eq,f.same _ (h.read big ij t),sub_self]

theorem lost {Z : Matrix N N E} (t : Z ∈ U) : Lost ρ (Z-f.applyAll Z) := by
  refine ⟨f.residue h big t,?_⟩
  intro i j ij a
  rw [diff_sub,← f.apply_diff]
  exact f.residue h big (h i j ij a _ t)

variable [Fintype K] [CharP K p] [Module (ZMod p) E]

theorem residual_image (rank : ¬ p ∣ Nat.card N) (Z : Matrix N N E) :
    f.applyAll Z - centralTrace ρ p (f.applyAll Z) ∈ U := by
  induction Z using Matrix.induction_on' with
  | h_zero => rw [map_zero,map_zero,sub_zero]; exact U.zero_mem
  | h_add X Y hX hY =>
    rw [map_add,map_add,add_sub_add_comm]
    exact U.add_mem hX hY
  | h_std_basis i j x =>
    change (single i j x).map _ - centralTrace ρ p ((single i j x).map _) ∈ U
    rw [map_single]
    by_cases e : i = j
    · subst j
      exact h.remove_scalar big (f.into _) rank i
    rw [central_eval,trace_single_eq_of_ne _ _ _ e,map_zero,smul_zero,flat,diagonal_zero,sub_zero]
    exact f.into x _ _ e

end BimoduleMap
end QIso.Coefficient
