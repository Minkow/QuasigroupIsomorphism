import Quasigroup.PrimeCutsMemo
import Quasigroup.SiftAggregate
import Quasigroup.PrimeCutsFileCost

/-! Local preparation on the supplied generators. Arbitrary repetitions in generator lists are allowed. Summing dimensions before estimating keeps the preprocessing bound independent of the number of zero projections. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

open Short Schreier
variable {I : Type u} [Fintype I] {D : I → Input G}
    [∀ i, DecidableEq (D i).V] {q : ℕ}
    (b : ∀ i, (D i).Basis) (S : ∀ i, List (D i).X)
    (vol : volume D ≤ 2^a)
variable {order : List I} (all : ∀ i, i ∈ order) (unique : order.Nodup)

def preload (D : I → Input G) [∀ i, DecidableEq (D i).V] (order : List I)
    (points : ∀ i, List (D i).V) (T : ∀ i, List (D i).X) :=
  (order.map (fun i => Sims.memoCost (points i) ((D i).p^(points i).length) (T i))).sum

variable [Finite G] (size : Nat.card G ≤ 2^q)

omit [Fintype I] in
include size in
theorem prepare_one (i : I) :
    Sims.memoCost ((D i).vectors (b i)) ((D i).p^((D i).vectors (b i)).length) (S i) ≤
      Sims.allowance (D i).d (slotsAt D i) q (S i).length := by
  have bound := (D i).reduce_size (b i) (S i) size
  rw [Input.reduceKeys,← Sims.chosen] at bound
  have h := Sims.charge _ _ _ bound
  rwa [Input.vector_length] at h ⊢

include all unique vol
include size in
theorem prepare_all {r : ℕ} (len : ∀ i, (S i).length ≤ r) :
    preload D order (basisData D b) S ≤ Sims.allowance a (a*2^a) q r := by
  rw [preload,sum_file all unique]
  exact (Finset.sum_le_sum (fun i _ => prepare_one b S size i)).trans
    (Sims.aggregate (dimensions vol) (total_slots vol) len q)

omit [Finite G] in
theorem cached_query (x : G) :
    fileReads D (cached D order (basisData D b) S) x ≤ a*(2*(a*2^a)+1) := by
  rw [cache_eq]
  exact file_query b _ vol all unique x

end QIso.PrimeCuts

