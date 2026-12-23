import Quasigroup.MatrixMeetStepSize

/-! An ordered scan visits a coordinate only after all predecessors have succeeded. The invariant holds for any input list, including repeats. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.MatrixMeet
open Carry BlockTest Tensor Gluing Short Schreier Glue
universe u v w z
open Wiring
variable {I : Type v} (A : I → Axis.{u})
attribute [local instance] double
variable {d : ℕ}
variable [Fintype I] (T : ∀ i, Solver (A i))

def cost (i : I) : State (Both A) → ℕ
  | none => 0
  | some (r,S) => (query (A i) (T i) (S.map (atSlot A i)) (target A i r)).calls

def scan : List I → State (Both A) → State (Both A) × ℕ
  | [],s => (s,0)
  | i::L,s =>
    let t := scan L (step A T i s)
    (t.1,cost A T i s + t.2)

theorem stopped (L : List I) : scan A T L none = (none,0) := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [scan,step,ih,cost,Nat.add_zero]

theorem scan_iff (L : List I) (s : State (Both A)) (g : Both A) :
    (reply (scan A T L s).1).denotes g ↔
      (reply s).denotes g ∧ ∀ i ∈ L, g.1 i = g.2 i := by
  induction L generalizing s with
  | nil => simp [scan]
  | cons i L ih =>
    simp only [scan,ih,step_iff,List.forall_mem_cons,and_assoc]

theorem scan_cost (L : List I) (s : State (Both A)) :
    (scan A T L s).2 ≤ (L.map fun i => (Nat.card (A i).V)^10).sum := by
  induction L generalizing s with
  | nil => exact le_rfl
  | cons i L ih =>
    simp only [scan,List.map_cons,List.sum_cons]
    refine Nat.add_le_add ?_ (ih _)
    cases s with
    | none => exact Nat.zero_le _
    | some q => exact calls _ _ _ _

theorem valid (S : List I) (all : ∀ i, i ∈ S) (r : State (Both A)) (g : Both A) :
    (reply (scan A T S r).1).denotes g ↔ (reply r).denotes g ∧ g.1 = g.2 := by
  rw [scan_iff]
  exact and_congr_right fun _ =>
    ⟨fun h => funext fun i => h _ (all i),fun h i _ => congrFun h i⟩

theorem same_on (S L : List I) (same : ∀ i, i ∈ S ↔ i ∈ L) (r : State (Both A)) (g : Both A) :
    (reply (scan A T S r).1).denotes g ↔ (reply (scan A T L r).1).denotes g := by
  simp only [scan_iff,same]

end QIso.MatrixMeet

