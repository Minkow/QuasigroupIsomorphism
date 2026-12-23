import Quasigroup.SmallMoveTour
import Quasigroup.SmallMoveJoint
import Quasigroup.OrbitCharge

/-! Primitive generators come from point stabilizers, independently for each label. They cannot in general be obtained by projecting generators of the common kernel. -/
set_option autoImplicit false
namespace QIso.SmallMove
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
  Short Cut
universe u v w t
variable {W : Type v} [Group W] {I : Type t} {p d l c : ℕ} [Fact p.Prime]
    (F : Family.{u,v,t} W I p)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

variable {X : Type w} [MulAction W X] [DecidableEq X] [DecidableEq I]
  (U : List X) (m : ℕ) (S : List W) (h : ∀ i w, F.act w i = i ↔ w ∈ F.stab i)

open Isolation

def restricted (i : I) (w : W) : (F.Q i).Marginal :=
  if k : F.act w i = i then F.action i ⟨w,(h i w).mp k⟩ else 1

def acquire (b : ℕ) (i : I) :=
  let T := (cross U m S (fun w => decide (F.act w i = i)) b).2
  T.map (restricted F h i)

theorem same_keys (i : I) (T : List W) (e : groupOf T = F.stab i) :
    T.map (restricted F h i) = (asKeys e).map (F.action i) := by
  conv => lhs; rw [←as_keys e,List.map_map]
  apply List.map_congr_left
  intro w _
  change restricted F h i w.val = _
  rw [restricted,dif_pos ((h _ _).mpr w.property)]

variable [Finite W] [Finite X] [Finite I] (base : Sims.Base (⊤ : Subgroup W) U)
    (deg : Nat.card X ≤ m) (gen : groupOf S = ⊤) {b : ℕ} (labels : Nat.card I ≤ b)
include base deg gen labels

theorem acquire_exact (i : I) :
    groupOf (acquire F U m S h b i) = ⊤ ∧
      2^(acquire F U m S h b i).length ≤ Nat.card W := by
  have eq : F.stab i = Overlap.Axes.fixed F.act i := by
    ext w
    exact (h i w).symm
  have bd : (F.stab i).index ≤ b := by
    rw [eq]
    exact (Overlap.Axes.fixed_index F.act i).trans labels
  let f := fun w => decide (F.act w i = i)
  have ok (w : W) : f w = true ↔ w ∈ F.stab i := decide_eq_true_iff.trans (h i w)
  have z := (cross_exact U m S base deg gen ok bd).2.2
  rw [acquire,List.length_map,same_keys F h _ _ z.1,Sims.project,all_keys,
    map_top_of_surjective _ (F.onto i)]
  exact ⟨rfl,z.2⟩

end QIso.SmallMove

