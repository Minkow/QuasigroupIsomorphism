import Quasigroup.FibreActionTuple
import Quasigroup.BatchOrder

/-! Fixing the marked tuple is equivalent to being trivial on its batch. Agreement on roots extends by multiplication and both division operations. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreAction
open Glue Active Equiv
universe u
variable {G H Z : Type u} [Group G] [Group H] [Group Z]
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19000
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Family.Call V a b O}
open Glue.Family
universe v w
variable {σ : Type v} {τ : Type w} {arity : σ → ℕ} (U : Family.Base V G)
  (c : Paint α arity τ) (s : BatchSeed.Cap V k)
include s in
theorem marked : Detects (U.independentKernel c) (tuples k (U.point c)) := by
  intro i
  obtain ⟨w,all,lim⟩ := pad s i
  refine ⟨w,fun x => ?_⟩
  let z := (U.split c).symm x
  change (fun j => U.point c z.val (w j)) = w ↔ x i = 1
  constructor
  · intro q
    have sub : (↑(BatchSeed.roots V i) : Set α) ⊆ V.row {i} := by
      rw [BatchSeed.split]
      exact fun _ h => Or.inr (BatchSeed.present _ _ h)
    have cover : V.row {i} ⊆ P.gen (↑V.H.S ∪ ↑(BatchSeed.roots V i)) := by
      rw [BatchSeed.generated]
      exact P.seed _
    have eq : U.evaluate c i z = U.evaluate c i 1 := by
      apply U.determined c i _ sub cover
      intro y hy
      obtain ⟨j,rfl⟩ := all y hy
      change U.point c z.val (w j) = U.point c 1 (w j)
      rw [map_one,Perm.one_apply]
      exact congrFun q j
    have r : (U.split c z) i = (U.split c 1) i := Subtype.ext eq
    rw [map_one,show U.split c z = x from (U.split c).apply_symm_apply x] at r
    exact r
  intro h
  funext j
  rcases lim j with l|l
  · exact U.old_fixed c z _ l
  exact ((U.action c).at_one x i).mp h (w j) l
end QIso.FibreAction

