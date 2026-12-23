import Quasigroup.PrimeCutsFetch
import Quasigroup.PrimeCutsReaderKeys
import Quasigroup.SiftRebuild

/-! Use one retained membership table for each local projection and for each of the two filters in the ambient group. Every definition up to fast is executable on the supplied data. -/
set_option autoImplicit false
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

open Short Schreier
variable {I : Type u} (D : I → Input G)
  [∀ i, DecidableEq (D i).V] (order : List I)
  (points : ∀ i, List (D i).V) (S : ∀ i, List (D i).X)
variable {Y : Type v} [MulAction G Y] [DecidableEq Y] (V : List Y) (m : ℕ) (A : List G)

def retain (i : I) : Sims.Memo (D i).X (D i).V :=
  Sims.memo (points i) ((D i).p^(points i).length) (S i)

def cached : File D := order.map fun i => ⟨i,(retain D points S i).reader⟩

def fast (n : ℕ) : List G × List G :=
  let F := cached D order points S
  let keys := (Sims.memo V m A).selected
  let T := tour (ask D F) keys n
  (T,(Sims.memo V m (raw (ask D F) keys T)).selected)

theorem cache_eq :
    cached D order points S =
    compile D order points (fun i => (D i).reduceKeys (points i) (S i)) := by
  simp only [cached,compile,retain,Sims.kept,Sims.chosen,Input.reduceKeys,Input.load]

theorem same_query (b : ∀ i, (D i).Basis) :
    ask D (cached D order (basisData D b) S) =
      ask D (compile D order (basisData D b) S) := by
  funext g
  rw [cache_eq,ask,ask,compile,compile,List.all_map,List.all_map]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,Function.comp_apply,Input.load,basisData,Input.vector_length]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [Sims.prepare_exact (D i).size.le ((D i).base_of_basis (b i)),
    Sims.prepare_exact (D i).size.le ((D i).base_of_basis (b i)),Input.reduce_eq]

theorem fast_eq (b : ∀ i, (D i).Basis) (n : ℕ) :
    fast D order (basisData D b) S V m A n = fetch D order (basisData D b) S V m A n := by
  simp only [fast,Sims.chosen,same_query,fetch,trimList,sweep]

end QIso.PrimeCuts

