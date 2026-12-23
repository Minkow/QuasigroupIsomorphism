import Quasigroup.EliminationMatrix

/-! When a solution exists, the solver returns a particular point. For a
homogeneous system its direction list generates the full solution module. -/
set_option autoImplicit false
namespace QIso.Elimination
universe u v w i t
variable {K : Type u} [Field K] {C : Type v}

open Submodule
variable {V : Type w} [AddCommGroup V] [Module K V]

variable {n : ℕ} (e : V ≃ₗ[K] (Fin n → K))

variable [DecidableEq K] (L : List (Equation K V))

def answer := (Dense.solve (L.map (Dense.store e))).getD (start K n)

def particular := (packed e).val (answer e L).center

def generators := (answer e L).dirs.map (packed e).val

theorem answer_eq (ok : ∃ x, ∀ r ∈ L, r.Holds x) :
    Dense.solve (L.map (Dense.store e)) = some (answer e L) := by
  unfold answer
  cases h : Dense.solve (L.map (Dense.store e)) with
  | some D => rfl
  | none => exact ((Dense.failure e L).mp h ok).elim

theorem solves (ok : ∃ x, ∀ r ∈ L, r.Holds x) : ∀ r ∈ L, r.Holds (particular e L) :=
  (Dense.success e (answer_eq e L ok) _).mp ((packed e).center _)

theorem count (ok : ∃ x, ∀ r ∈ L, r.Holds x) : (generators e L).length = n := by
  rw [generators,List.length_map,Dense.size (answer_eq e L ok)]

theorem kernel (zero : ∀ r ∈ L, r.Holds 0) (x : V) :
    x ∈ span K {y | y ∈ generators e L} ↔ ∀ r ∈ L, r.Holds x := by
  let S := packed e
  let D := answer e L
  have t (v : V) : S.inFlat D v ↔ ∀ r ∈ L, r.Holds v :=
    Dense.success e (answer_eq e L ⟨0,zero⟩) _
  have eq : {y | y ∈ generators e L} = S.val '' {c | c ∈ D.dirs} := by
    ext y
    exact List.mem_map
  rw [eq,← t]
  change x ∈ S.direction D ↔ x - S.val D.center ∈ S.direction D
  have a : S.val D.center ∈ S.direction D := by
    have u : 0 - S.val D.center ∈ S.direction D := (t _).mpr zero
    simpa only [zero_sub,neg_neg] using (S.direction D).neg_mem u
  exact ⟨fun b => (S.direction D).sub_mem b a,
    fun b => by simpa using (S.direction D).add_mem b a⟩

end QIso.Elimination
