import Supplement.DeletedModel

/-!
# Two coordinate systems after extending scalars

A chart pairs a basis of a space over its own field with a basis of the
common ambient space. Taking coefficients against *any* linear functional
on the extension field intertwines the actions. No Galois trace divided
by the extension degree is used.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Finset
universe u v w t

structure ScalarChart (K V : Type v) (C Z : Type w) [Field K] [AddCommGroup V] [Module K V]
    [Field C] [Algebra K C] [AddCommGroup Z] [Module C Z] where
  n : ℕ
  base : V ≃ₗ[K] (Fin n → K)
  ext : Z ≃ₗ[C] (Fin n → C)

namespace ScalarChart

variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {C Z : Type w} [Field C] [Algebra K C] [AddCommGroup Z] [Module C Z]
  (A : ScalarChart K V C Z)

def incl : V →+ Z where
  toFun x := A.ext.symm (fun i => algebraMap K C (A.base x i))
  map_zero' := by simp; rfl
  map_add' x y := by
    apply A.ext.injective
    simp only [map_add,A.ext.apply_symm_apply]
    ext i
    simp

def proj (l : C →ₗ[K] K) : Z →+ V where
  toFun x := A.base.symm (fun i => l (A.ext x i))
  map_zero' := by simp; rfl
  map_add' x y := by
    apply A.base.injective
    simp only [map_add,A.base.apply_symm_apply]
    ext i
    simp

theorem coords (x : V) (i : Fin A.n) :
    A.ext (A.incl x) i = algebraMap K C (A.base x i) :=
  congrFun (A.ext.apply_symm_apply _) i

theorem read (l : C →ₗ[K] K) (z : Z) (i : Fin A.n) :
    A.base (A.proj l z) i = l (A.ext z i) :=
  congrFun (A.base.apply_symm_apply _) i

theorem injective : Function.Injective A.incl := by
  intro x y e
  apply A.base.injective
  funext i
  apply (algebraMap K C).injective
  rw [←A.coords,←A.coords,e]

theorem scale (c : K) (x : V) : A.incl (c • x) = algebraMap K C c • A.incl x := by
  apply A.ext.injective
  funext i
  rw [A.coords,map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    smul_eq_mul,map_mul,A.coords]

theorem project_scale (l : C →ₗ[K] K) (c : C) (x : V) :
    A.proj l (c • A.incl x) = l c • x := by
  apply A.base.injective
  funext i
  rw [A.read,map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,A.coords,smul_eq_mul,
    mul_comm,←Algebra.smul_def,map_smul,smul_eq_mul,mul_comm,smul_eq_mul]

theorem detect {z : Z} (ne : z ≠ 0) : ∃ l : C →ₗ[K] K, A.proj l z ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, A.ext z i ≠ 0 := by
    by_contra! t
    exact ne (A.ext.injective ((funext t).trans (map_zero A.ext).symm))
  obtain ⟨l,h⟩ := SmallIndex.prescribed (K := K) _ hi 1
  refine ⟨l,fun e => one_ne_zero (α := K) ?_⟩
  rw [←h,←A.read,e,map_zero]
  rfl

def unit (i : Fin A.n) := A.base.symm (Pi.single i 1)

theorem unit_coord (i j : Fin A.n) : A.base (A.unit i) j = if j = i then 1 else 0 := by
  simp [unit,Pi.single_apply]

theorem expand (z : Z) : ∑ i, A.ext z i • A.incl (A.unit i) = z := by
  apply A.ext.injective
  rw [map_sum]
  funext j
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,A.coords,A.unit_coord]
  simp

theorem intertwine (l : C →ₗ[K] K) (a : V ≃ₗ[K] V) (g : Z ≃ₗ[C] Z)
    (h : ∀ x, g (A.incl x) = A.incl (a x)) (z : Z) :
    A.proj l (g z) = a (A.proj l z) := by
  rw [←A.expand z]
  simp only [map_sum,map_smul,h,A.project_scale]

end ScalarChart
end QIso.Supplement
