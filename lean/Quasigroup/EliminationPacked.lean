import Quasigroup.EliminationSolve
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Store the current columns as arrays to avoid repeated evaluation of
nested coordinate functions. The initial direction set is the coordinate basis. -/
set_option autoImplicit false
namespace QIso.Elimination
universe u v w i t
variable {K : Type u} [Field K] {C : Type v}

open Submodule
variable {V : Type w} [AddCommGroup V] [Module K V]

variable {n : ℕ} (e : V ≃ₗ[K] (Fin n → K))

def axpy (x : Vector K n) (c : K) (y : Vector K n) : Vector K n :=
  Vector.ofFn (fun i => x.get i + c * y.get i)

omit [Field K] in
theorem get_tab (f : Fin n → K) : (Vector.ofFn f).get = f :=
  funext fun i => Vector.getElem_ofFn i.isLt

theorem get_axpy (x : Vector K n) (c : K) (y : Vector K n) :
    (axpy x c y).get = x.get + c • y.get := get_tab _

def packed : Storage K V (Vector K n) where
  val z := e.symm z.get
  add := axpy
  law x c y := by rw [get_axpy,map_add,map_smul]

def axis (K : Type u) [Field K] (i : Fin n) : Vector K n :=
  Vector.ofFn (fun j => if j = i then 1 else 0)

def start (K : Type u) [Field K] (n : ℕ) : Flat (Vector K n) :=
  ⟨Vector.ofFn (fun _ => 0),(List.finRange n).map (axis K)⟩

theorem start_length : (start K n).dirs.length = n := by simp [start]

theorem coordinate (x : Fin n → K) :
    ∑ i, x i • (axis K i).get = x := by
  have h (i : Fin n) : x i • (axis K i).get = Pi.single i (x i) := by
    funext j
    rw [axis,get_tab,Pi.smul_apply,smul_eq_mul]
    rcases eq_or_ne j i with rfl|a
    · rw [if_pos rfl,mul_one,Pi.single_eq_same]
    rw [if_neg a,mul_zero,Pi.single_eq_of_ne a]
  simp only [h,Finset.univ_sum_single]

theorem expand (v : V) : ∑ i, e v i • (packed e).val (axis K i) = v := by
  change ∑ i, e v i • e.symm (axis K i).get = _
  simp only [← map_smul,← map_sum,coordinate,e.symm_apply_apply]

theorem all_start (v : V) : (packed e).inFlat (start K n) v := by
  have full (x : V) : x ∈ (packed e).direction (start K n) := by
    rw [←expand e x]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      ((packed e).member _ (List.mem_map_of_mem (List.mem_finRange _)))
  exact full _

end QIso.Elimination
