import Quasigroup.EliminationMatrix

/-! Verification for arbitrary arrays of coefficients. There is no rank
or consistency promise on a dense input. -/
set_option autoImplicit false
namespace QIso.Elimination
universe u v w i t
variable {K : Type u} [Field K] {C : Type v}

open Submodule
variable {V : Type w} [AddCommGroup V] [Module K V]

variable {n : ℕ} (e : V ≃ₗ[K] (Fin n → K))

namespace Dense
def evaluate (r : Dense K n) (x : Fin n → K) := ∑ i, x i * r.coefficients.get i

def equation (r : Dense K n) : Equation K (Fin n → K) where
  form := {
    toFun := evaluate r
    map_add' x y := by simp only [evaluate,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    map_smul' c x := by
      simp only [evaluate,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,Finset.mul_sum] }
  rhs := r.rhs

def view (K : Type u) [Field K] (n : ℕ) : Storage K (Fin n → K) (Vector K n) :=
  packed (n := n) (LinearEquiv.refl K (Fin n → K))

variable [DecidableEq K] (L : List (Dense K n))

theorem data : solve L = (view K n).solve (L.map equation) (start K n) := by
  rw [Storage.solve,List.map_map]
  rfl

theorem correct (x : Fin n → K) :
    (view K n).denotes (solve L) x ↔ ∀ r ∈ L, evaluate r x = r.rhs := by
  rw [data,Storage.correct]
  simp only [view,all_start,true_and,List.forall_mem_map]
  rfl

theorem empty_iff : solve L = none ↔ ¬∃ x, ∀ r ∈ L, evaluate r x = r.rhs := by
  rw [data,Storage.reject]
  simp only [view,all_start,true_and,List.forall_mem_map]
  rfl

end Dense

end QIso.Elimination
