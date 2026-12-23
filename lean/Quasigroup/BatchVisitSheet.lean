import Quasigroup.BatchVisitInvoice
import Quasigroup.BatchBaseRun
import Quasigroup.NameSeedProduct

/-! Return a new point sheet using the trace obtained from the stored profile comparison and the full initial comparison coset. Negative preliminary comparisons retain their costs. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchVisit
open Equiv Short Schreier Glue Geometry Outline Carry Clifford
universe u v w t
variable {α β δ : Type u} [Fintype α] [Fintype β] [Fintype δ]
    {P : Table α} {Q : Table β} {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
    {n c k l : ℕ} {R : List Axis.{u}} {ε : ℝ}
set_option maxHeartbeats 6800000
set_option synthInstance.maxSize 23100
set_option synthInstance.maxHeartbeats 380000
open Follow
variable {v : Axis.{u}} {W : Type u} [AddCommGroup W] [Finite W]
    {A : Profile P v.V} {B : Profile Q W} (a : Place A H H') (b : Place B K K')
    (o : Sheet H K) (p : Plan A B (a.gate b o))
variable (w : FibreScale.Ready n c ε) (law : KnownBoard.Laws.{u} c)
    (ambient : Fintype.card δ ≤ n) (room : Carry.volume (v::R) ≤ 2 * Real.logb 2 n)
    (t : PointCode.Record o R (Follow.price n (PrimeCuts.tableZ n ε)))
variable {m : ℕ} (inc : H.S ⊆ H'.S) (tag : Ink δ) (request : Request H'.S)
    (small : BatchSeed.Cap A.part k) (lim : Fintype.card α ≤ 2^l)
    (top : k ≤ PrimeCuts.tableZ n ε ^ 6) (enf : a.Enforces b request)

def pack (r : Reply (Perm δ))
    (valid : r.Correct (· ∈ (clipped H'.S K'.S (o.advance H' K' inc tag request).rule).accepts))
    (count : ℕ) (nodes : count ≤ 3+6*(l*k*Fintype.card α)) (bill : Charge n c ε) :
    NameSeed.Product o H' K' inc tag request (3+6*(l*k*Fintype.card α)) n (BatchFee.step c) ε := by
  let u := o.advance H' K' inc tag request
  let result := u.repack r valid
  have e : result.data.read.accepts = u.rule.accepts := Sweep.Problem.repack_eq _ _ _
  refine ⟨result,count,bill.amount,e,?_,nodes,bill.paid⟩
  intro g
  change result.permits g ↔ u.permits g
  rw [Sheet.permits,e,Sweep.Problem.permits]
  rfl

def build (scope : l ≤ costLog n) (z : NameSeed.Report A B (a.gate b o) m n c ε) :
    NameSeed.Product o H' K' inc tag request (3+6*(l*k*Fintype.card α)) n (BatchFee.step c) ε := by
  cases z.data with
  | no bad =>
    refine pack (α := α) (k := k) (l := l) o inc tag request .no ?_ 0 (Nat.zero_le _)
      ⟨z.cost,z.paid.trans (none_paid w.toReady)⟩
    intro f
    exact ⟨fun v => Set.notMem_empty f ((a.early b o inc tag request enf bad).subset v.1),False.elim⟩
  | yes u =>
    let r := BatchBase.plan a b o w law ambient room t u small top (Place.tags o tag request)
      lim a.i b.i scope
    exact pack (α := α) (k := k) (l := l) o inc tag request (a.project b o tag request r.trace)
      (a.project_ok b o inc tag request enf r.trace) _ r.trace.count
      ⟨z.cost + r.amount,by rw [Nat.cast_add]; exact (add_le_add z.paid r.paid).trans (invoice w.toReady)⟩

end QIso.BatchVisit

