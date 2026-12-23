import Quasigroup.PlaneScanFinite

/-! Produce exactly the split direction table of an admissible chart, including the artificial split refinement in unmarked characteristic two. Its length is at most the number of vectors of the chosen constituent. -/
set_option autoImplicit false
namespace QIso.PlaneScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,u,u} p} {N : Subgroup Q.Marginal}
    (T : Realization N)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
open Clifford.Embedded Trim
variable (S : List N) (gen : groupOf S = ⊤) (D : CyclicField.Data N Q.X)
    (M : CyclicField.Data.Model D T.E.U T.K T.E.act) (P : T.Split)
open Subgroup
variable (O : Polar.Model T.K T.E.U)
    (h : (T.E.aut T.overK).range = ⁅isometries O,isometries O⁆)
    (B : FormScan.Table D.V) (c : T.K)
    (matchB : ∀ x y, B x y = M.code (c * O.B (M.e x) (M.e y)))

def solve {G : Type u} [Group G] {X : Type v} [AddCommGroup X]
    [DistribMulAction G X] (S : List G) (D : CyclicField.Data G X)
    (B : FormScan.Table D.V) (n : ℕ) :=
  let A := RefineScan.refineTable S D B
  chart D B A.get n

include gen M P h matchB
theorem solved (r : 2 ≤ T.rank) (nz : c ≠ 0) :
    let n := pairs T.rank
    let R := solve S D B (pairs D.rank)
    (∃ C : Polar.Chart O n, Lists D M c O C R) ∧
      R.length = D.q^(2*n) ∧ R.length ≤ D.table.entries.length := by
  have u : D.rank = T.rank := M.rank
  have k := (shape T.rank).1
  have v := root D B M c nz O matchB
  let A := RefineScan.refineTable S D B
  have t (a : O.marked = true) (x : T.E.U) :
      A.get (M.e.symm x) = 0 ↔ O.q x = 0 := by
    rw [show A.get (M.e.symm x) = 0 ↔ O.q (M.e (M.e.symm x)) = 0 from
      RefineScan.null_iff T S gen D M P O h B c matchB r a nz _, M.e.apply_symm_apply]
  obtain ⟨⟨C,i⟩,b⟩ := retry (U := A.get) v t k
  rw [u]
  refine ⟨⟨C,lists D M c O C i⟩,b,?_⟩
  have sz := KeySpace.tuple_count D M
  rw [KeySpace.tuples,Numbering.word_count,CyclicField.Data.keys,List.length_map,
    KeySpace.dim_eq D M,u] at sz
  apply b.le.trans
  rw [←sz]
  exact Nat.pow_le_pow_right (show 0 < D.q by rw [M.count]; exact Nat.card_pos) (by omega)

end QIso.PlaneScan

