import Quasigroup.EliminationPacked

/-! Executable dense systems. Each input coefficient is formed once,
including when the equations come from a representation. -/
set_option autoImplicit false
namespace QIso.Elimination
universe u v w i t
variable {K : Type u} [Field K] {C : Type v}

open Submodule
variable {V : Type w} [AddCommGroup V] [Module K V]

variable {n : ℕ} (e : V ≃ₗ[K] (Fin n → K))

structure Dense (K : Type u) (n : ℕ) where
  coefficients : Vector K n
  rhs : K

namespace Dense

def row (r : Dense K n) : Row K (Vector K n) :=
  ⟨fun x => ∑ i, x.get i * r.coefficients.get i,r.rhs⟩

def store (r : Equation K V) : Dense K n :=
  ⟨Vector.ofFn (fun i => r.form ((packed e).val (axis K i))),r.rhs⟩

theorem exact_row (r : Equation K V) : (store e r).row = (packed e).encode r := by
  unfold row store Storage.encode
  congr 1
  funext x
  dsimp only [Function.comp_apply]
  rw [get_tab]
  have h := congrArg r.form (expand e ((packed e).val x))
  rw [map_sum] at h
  simp only [packed,LinearEquiv.apply_symm_apply,map_smul,smul_eq_mul] at h
  exact h

variable [DecidableEq K]

def solve (L : List (Dense K n)) : Option (Flat (Vector K n)) :=
  run axpy (L.map row) (start K n)

theorem same (L : List (Equation K V)) :
    solve (L.map (store e)) = (packed e).solve L (start K n) := by
  rw [solve,List.map_map]
  have t : row ∘ store e = (packed e).encode := funext (exact_row e)
  rw [t]
  rfl

theorem size {L : List (Dense K n)} {D : Flat (Vector K n)} (h : solve L = some D) :
    D.dirs.length = n :=
  (length axpy (L := L.map row) h).trans start_length

theorem success {L : List (Equation K V)} {D : Flat (Vector K n)}
    (h : solve (L.map (store e)) = some D) (x : V) :
    (packed e).inFlat D x ↔ ∀ r ∈ L, r.Holds x := by
  rw [same] at h
  exact (Storage.success h x).trans (and_iff_right (all_start e x))

theorem failure (L : List (Equation K V)) :
    solve (L.map (store e)) = none ↔ ¬∃ x, ∀ r ∈ L, r.Holds x := by
  rw [same,Storage.reject]
  simp only [all_start,true_and]

end Dense

end QIso.Elimination
