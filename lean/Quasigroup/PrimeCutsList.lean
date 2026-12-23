import Quasigroup.PrimeCutsLoad
import Quasigroup.PrimeCutsPrices

/-! The compiled object is a list of labeled tables. Each query scans that list and does no preprocessing. -/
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

abbrev File := List (Σ i, Sims.Reader (D i).X (D i).V)

def compile : File D := order.map fun i => ⟨i,(D i).load (points i) (S i)⟩

def ask (F : File D) (g : G) : Bool := F.all fun k => k.2.test ((D k.1).view g)

theorem size_file : (compile D order points S).length = order.length := by simp [compile]

theorem freeze (g : G) :
    ask D (compile D order points S) g =
      testPrepared D order (fun i => (D i).load (points i) (S i)) g := by
  simp [ask,compile,testPrepared,List.all_map,Function.comp_def]

noncomputable def basisData (b : ∀ i, (D i).Basis) := fun i => (D i).vectors (b i)

theorem answer (B : ∀ i, (D i).Answer l) (b : ∀ i, (D i).Basis) (all : ∀ i, i ∈ order)
    (gen : ∀ i, groupOf (S i) = (B i).cut.domain) (g : G) :
    ask D (compile D order (basisData D b) S) g = true ↔ g ∈ joint (projections D B) := by
  rw [freeze]
  simp only [testPrepared,List.all_eq_true,all,true_implies,basisData]
  rw [joint,Subgroup.mem_iInf]
  exact forall_congr' fun i => (D i).load_correct (B i) (b i) (gen i) _

end QIso.PrimeCuts

