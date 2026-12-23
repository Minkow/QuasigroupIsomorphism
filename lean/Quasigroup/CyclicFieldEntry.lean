import Quasigroup.CyclicFieldCopy
import Quasigroup.CyclicFieldPackage
import Quasigroup.CyclicFieldInverse

/-! Read the natural dimension, field degree, scalar action and an embedded copy from the input keys. Correctness is proved relative to any valid split and therefore fixes both recovered numerical parameters. -/
set_option autoImplicit false
namespace QIso.CyclicField
open CyclicScan Short Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
universe u v w
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p}
    {N : Subgroup Q.Marginal} (T : Realization N) (P : T.Split)
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 790000


open FlagScan
variable (S : List N) (gen : groupOf S = ⊤) (A : Deck Q.X)

include P

theorem compute_exact :
    Nonempty (Data.Model (compute S gen A) T.E.U T.K T.E.act) := by
  letI : Nontrivial Q.X := T.E.inj.nontrivial
  letI := A.dec
  letI := A.present
  let x := first S A.entries
  have m : Minimal S x := minimal S A.all
  letI := move S gen x
  obtain ⟨B,h⟩ := chart T P S gen m
  rw [← h]
  exact package S A gen m B

theorem numbers :
    let D := compute S gen A
    D.degree p = T.degree ∧ D.q = p^T.degree ∧ D.rank = T.rank ∧
    Q.a = P.count * (D.degree p * D.rank) := by
  obtain ⟨M⟩ := compute_exact T P S gen A
  have c := M.degree (Fact.out : p.Prime).one_lt T.field_size
  refine ⟨c,M.count.trans T.field_size,M.rank,?_⟩
  rw [c,M.rank]
  exact P.dimension
end QIso.CyclicField

