import Quasigroup.MatrixCostBill

/-! Each representative at the terminal image incurs one matrix call on the reset target. The extra unit for combining answers incurs no matrix call. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.MatrixCost
open Short Schreier Glue Gluing Tensor Mixed
universe u v w r t
variable {G : Type u} [Group G] {C : Type w} [Group C]
  {D : Type r} [Group D] {M : Type v} [AddCommGroup M]
  [DistribMulAction C M] [DistribMulAction D M] [DistribMulAction G M]
  {p N n b c : ℕ}
set_option maxHeartbeats 1610000
set_option synthInstance.maxHeartbeats 159000
set_option synthInstance.maxSize 10400

namespace Bill

def singles {I : Type*} (L : List I) (f : I → Fin (b+1)) :
    Bill (1+(L.map fun _ => 1).sum) b :=
  (empty 1 b).add (sum L (fun _ => 1) (fun i => unit (Nat.le_of_lt_succ (f i).isLt)))

theorem single_count {I : Type*} (L : List I) (f : I → Fin (b+1)) :
    (singles L f).requests = L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [singles,add,sum,empty,unit,List.length_cons,Nat.zero_add] at *
    rw [ih,Nat.add_comm]

end Bill

variable [Finite D] [Finite M] [Nontrivial M] {s : MatrixSolver.{u,v,w} C M}
    (fee : Charge s b) (bound : Nat.card D ≤ maxImage N (width M))

def terminal : Invoice (Mixed.last bound s) b := by
  intro J _ _ _ x q P w
  let d := Mixed.enumerate q bound x
  let y := x.sub q.right.ker d.generators d.generates
  let k := fee M (Section.same C M) _ y (q.left.comp q.right.ker.subtype)
    (left_only q) (P.on q.right.ker)
  exact Bill.singles d.reps (fun g =>
    let z := (k (P.reset g w)).1
    ⟨z.calls,Nat.lt_succ_of_le z.within⟩)

theorem terminal_count [Finite G] (x : Input G) (q : Maps G C D M) (P : Patch G M) (w : M) :
    (terminal fee bound G x q P w).requests = (Mixed.enumerate q bound x).reps.length := by
  unfold terminal
  apply Bill.single_count

end QIso.MatrixCost

