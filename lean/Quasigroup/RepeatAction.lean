import Quasigroup.SlotDecomposition

/-! Extend all maps on the first slot to the commutant. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.MatrixModule
open Module Matrix
universe u v w
variable {K : Type u} [Field K] {A : Type v} [Ring A] [Algebra K A]
    {W : Type w} [AddCommGroup W] [Module K W] (ρ : A →ₐ[K] End K W)
    {m : ℕ} [NeZero m] (E : Matrix (Fin m) (Fin m) K ≃ₐ[K] A)

abbrev commutant := Subalgebra.centralizer K (Set.range ρ)

omit [NeZero m] in
theorem tests (g : End K W) :
    g ∈ commutant ρ ↔ ∀ a, ρ a * g = g * ρ a := by
  rw [commutant,Subalgebra.mem_centralizer_iff]
  simp

theorem commutes (f : End K (U ρ E)) : repeatMap ρ E f ∈ commutant ρ := by
  rw [tests]
  intro a
  obtain ⟨M,rfl⟩ := E.surjective a
  induction M using Matrix.induction_on with
  | h_add p q hp hq => rw [map_add,map_add,add_mul,mul_add,hp,hq]
  | h_std_basis i j x =>
    have s : (single i j x : Matrix (Fin m) (Fin m) K) = x • single i j 1 := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [s,map_smul,map_smul,smul_mul_assoc,mul_smul_comm]
    congr 1
    apply LinearMap.ext
    intro v
    change matrix ρ E i j (repeatMap ρ E f v) = repeatMap ρ E f (matrix ρ E i j v)
    rw [← unit,← unit,repeat_enter,project_repeat]

def extend : End K (U ρ E) →ₐ[K] End K W where
  toFun := repeatMap ρ E
  map_one' := by
    apply determine ρ E
    intro i u
    rw [repeat_enter,End.one_apply,End.one_apply]
  map_zero' := by
    apply determine ρ E
    intro i u
    rw [repeat_enter,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
  map_mul' := by
    intro f g
    apply determine ρ E
    intro i u
    rw [End.mul_apply,repeat_enter,repeat_enter,repeat_enter,End.mul_apply]
  map_add' := by
    intro f g
    apply determine ρ E
    intro i u
    rw [LinearMap.add_apply,repeat_enter,repeat_enter,repeat_enter,LinearMap.add_apply,map_add]
  commutes' := by
    intro c
    apply determine ρ E
    intro i u
    rw [repeat_enter,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply,LinearMap.smul_apply,End.one_apply,End.one_apply,map_smul]

def toCentral : End K (U ρ E) →ₐ[K] commutant ρ :=
  (extend ρ E).codRestrict (commutant ρ) (commutes ρ E)

end QIso.MatrixModule
