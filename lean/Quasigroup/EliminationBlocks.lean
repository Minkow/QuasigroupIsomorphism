import Quasigroup.EliminationAnswer

/-! Split every vector equation into coordinates before elimination.
The row count includes repeated constraints and zero-width blocks. -/
set_option autoImplicit false
namespace QIso.Elimination
universe u v w i t
variable {K : Type u} [Field K] {C : Type v}

open Submodule
variable {V : Type w} [AddCommGroup V] [Module K V]

variable {n : ℕ} (e : V ≃ₗ[K] (Fin n → K))

variable [DecidableEq K] (L : List (Equation K V))

variable {W : Type i} [AddCommGroup W] [Module K W] {m : ℕ}
    (f : W ≃ₗ[K] (Fin m → K)) {J : Type t} (S : List J) (A : J → V →ₗ[K] W) (b : J → W)

def splitRow (j : J) (i : Fin m) : Equation K V :=
  ⟨(LinearMap.proj i).comp (f.toLinearMap.comp (A j)),f (b j) i⟩

def blocks : List (Equation K V) :=
  S.flatMap fun j => (List.finRange m).map (splitRow f A b j)

omit [DecidableEq K] in
theorem block_count : (blocks f S A b).length = S.length * m := by
  induction S with
  | nil => simp [blocks]
  | cons a s ih =>
    change ((List.finRange m).map (splitRow f A b a) ++ blocks f s A b).length = _
    rw [List.length_append,List.length_map,List.length_finRange,ih,List.length_cons,
      Nat.add_mul,one_mul,add_comm]

omit [DecidableEq K] in
theorem block_iff (x : V) :
    (∀ r ∈ blocks f S A b, r.Holds x) ↔ ∀ j ∈ S, A j x = b j := by
  constructor
  · intro h j m
    apply f.injective
    exact funext fun i => h _ (List.mem_flatMap.mpr
      ⟨j,m,List.mem_map_of_mem (List.mem_finRange i)⟩)
  intro h r m
  obtain ⟨j,t,u⟩ := List.mem_flatMap.mp m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp u
  exact congrFun (congrArg f (h j t)) i

def solution := particular e (blocks f S A b)

theorem solution_ok (ok : ∃ x, ∀ j ∈ S, A j x = b j) :
    ∀ j ∈ S, A j (solution e f S A b) = b j := by
  obtain ⟨x,h⟩ := ok
  exact (block_iff f S A b _).mp (solves e _ ⟨x,(block_iff f S A b x).mpr h⟩)

def spanningList := generators e (blocks f S A 0)

theorem spanning_count : (spanningList e f S A).length = n :=
  count e _ ⟨0,(block_iff f S A 0 0).mpr (fun j _ => map_zero (A j))⟩

theorem spanning_iff (x : V) :
    x ∈ span K {y | y ∈ spanningList e f S A} ↔ ∀ j ∈ S, A j x = 0 :=
  (kernel e _ ((block_iff f S A 0 0).mpr (fun j _ => map_zero (A j))) x).trans
    (block_iff f S A 0 x)

end QIso.Elimination
