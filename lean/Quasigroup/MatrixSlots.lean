import Quasigroup.FindDivisor
import Quasigroup.QuotientMaps

/-! Decomposing a module for a full matrix algebra. The isomorphism
E occurs only in the proof of the search. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.MatrixModule
open Module Matrix
universe u v w
variable {K : Type u} [Field K] {A : Type v} [Ring A] [Algebra K A]
    {W : Type w} [AddCommGroup W] [Module K W] (ρ : A →ₐ[K] End K W)
    {m : ℕ} [NeZero m] (E : Matrix (Fin m) (Fin m) K ≃ₐ[K] A)

def matrix (i j : Fin m) := ρ (E (single i j 1))

omit [NeZero m] in
theorem compose (i j k : Fin m) : matrix ρ E i j * matrix ρ E j k = matrix ρ E i k := by
  rw [matrix,matrix,matrix,← map_mul,← map_mul,single_mul_single_same,mul_one]

omit [NeZero m] in
theorem off (i j l k : Fin m) (ne : j ≠ l) :
    matrix ρ E i j * matrix ρ E l k = 0 := by
  rw [matrix,matrix,← map_mul,← map_mul,single_mul_single_of_ne _ _ _ _ ne,map_zero,map_zero]

omit [NeZero m] in
theorem total : ∑ i, matrix ρ E i i = 1 := by
  have h : ∑ i : Fin m, single i i (1 : K) = (1 : Matrix (Fin m) (Fin m) K) := by
    ext j k
    rw [Matrix.sum_apply,Fintype.sum_eq_single j (fun i h => Matrix.single_apply_of_row_ne h i k _)]
    by_cases e : j = k
    · subst k; simp
    rw [Matrix.single_apply_of_col_ne _ _ e,Matrix.one_apply,if_neg e]
  simp only [matrix,← map_sum,h,map_one]

abbrev first := LinearMap.range (matrix ρ E 0 0)
abbrev U := ↥(first ρ E)

def enter (i : Fin m) : U ρ E →ₗ[K] W := (matrix ρ E i 0).comp (first ρ E).subtype

def project (i : Fin m) : W →ₗ[K] U ρ E :=
  (matrix ρ E 0 i).codRestrict (first ρ E) fun w =>
    ⟨_,by rw [← End.mul_apply,compose]⟩

theorem back (i : Fin m) (u : U ρ E) : project ρ E i (enter ρ E i u) = u := by
  apply Subtype.ext
  change matrix ρ E 0 i (matrix ρ E i 0 u.val) = u.val
  obtain ⟨x,hx⟩ := u.property
  rw [← End.mul_apply,compose,← hx,← End.mul_apply,compose]

theorem disjoint {i j : Fin m} (ne : i ≠ j) (u : U ρ E) :
    project ρ E i (enter ρ E j u) = 0 := by
  apply Subtype.ext
  change matrix ρ E 0 i (matrix ρ E j 0 u.val) = 0
  rw [← End.mul_apply,off _ _ _ _ _ _ ne,LinearMap.zero_apply]

theorem unit (i j : Fin m) (x : W) :
    enter ρ E i (project ρ E j x) = matrix ρ E i j x := by
  change matrix ρ E i 0 (matrix ρ E 0 j x) = _
  rw [← End.mul_apply,compose]

theorem restore (x : W) : ∑ i, enter ρ E i (project ρ E i x) = x := by
  simp only [unit,← LinearMap.sum_apply,total,End.one_apply]

end QIso.MatrixModule
