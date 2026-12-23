import Quasigroup.LeviWitness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Four elementary shears realize a compensating pair of
diagonal entries. No square roots or scalar generators occur. -/
noncomputable section
set_option autoImplicit false
namespace QIso.BlockTest
open Matrix
universe u v
variable {K : Type u} [Field K] {I : Type v} [Fintype I] [DecidableEq I] {i j : I}

def balance (i j : I) (u : K) (l : I) :=
  if l = i then u else if l = j then u⁻¹ else 1

def diagonalWord (i j : I) (u : K) :=
  transvection i j (u-1) * (transvection j i (1 : K) *
    (transvection i j (u⁻¹-1) * (transvection j i (-u) * 1)))

theorem word_acts (h : i ≠ j) {u : K} (nz : u ≠ 0) :
    diagonalWord i j u = diagonal (balance i j u) := by
  ext r l
  unfold diagonalWord
  by_cases a : r = i
  · subst r
    have eq : balance i j u i = u := if_pos rfl
    rw [diagonal_apply,eq]
    simp only [transvection_mul_apply_same,transvection_mul_apply_of_ne _ _ _ _ h,
      transvection_mul_apply_of_ne _ _ _ _ h.symm,one_mul]
    change (1 : Matrix I I K) i l + (u⁻¹-1)*((1 : Matrix I I K) j l + -u * (1 : Matrix I I K) i l) +
      (u-1)*((1 : Matrix I I K) j l + -u * (1 : Matrix I I K) i l +
       ((1 : Matrix I I K) i l + (u⁻¹-1)*((1 : Matrix I I K) j l + -u * (1 : Matrix I I K) i l))) = _
    rw [show (if i = l then u else 0) = u * (1 : Matrix I I K) i l by
      rw [Matrix.one_apply]; split <;> simp]
    field_simp
    ring
  by_cases b : r = j
  · subst r
    have eq : balance i j u j = u⁻¹ := by simp [balance,h.symm]
    rw [diagonal_apply,eq]
    simp only [transvection_mul_apply_same,transvection_mul_apply_of_ne _ _ _ _ h,
      transvection_mul_apply_of_ne _ _ _ _ h.symm,one_mul]
    rw [show (if j = l then u⁻¹ else 0) = u⁻¹ * (1 : Matrix I I K) j l by
      rw [Matrix.one_apply]; split <;> simp]
    field_simp
    ring
  simp only [transvection_mul_apply_of_ne _ _ _ _ a,transvection_mul_apply_of_ne _ _ _ _ b,
    diagonal_apply,one_apply,balance,if_neg a,if_neg b]

end QIso.BlockTest
