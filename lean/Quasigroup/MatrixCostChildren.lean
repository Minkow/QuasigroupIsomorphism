import Quasigroup.MatrixCostCut
import Quasigroup.MatrixCostBlocks
import Quasigroup.MatrixCostTerminal

/-! Pass the matrix counter down the very section maps used at a cut or a block. Both embeddings keep the original uniform bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.MatrixCost
open Short Schreier Glue Gluing Tensor Mixed
universe u v w r t
variable {G : Type u} [Group G] {C : Type w} [Group C]
  {D : Type v} [Group D] {M : Type v} [AddCommGroup M]
  [DistribMulAction C M] [DistribMulAction D M] [DistribMulAction G M]
  {p N n b c : ℕ}
set_option maxHeartbeats 1610000
set_option synthInstance.maxHeartbeats 159000
set_option synthInstance.maxSize 10400

open Soluble.Linear Family
variable [Finite M] [Finite D] [IsSolvable D] (h : Actions C D M p N)
    {s : MatrixSolver.{u,v,w} C M} (fee : Charge s b)

def Subcalls (f : Smaller.{u,v,w} C p N n) (b : ℕ) :=
  ∀ (X : Type v) [AddCommGroup X] [Finite X] [DistribMulAction C X] (less : width X < n)
    (S : Type v) [Group S] [Finite S] [IsSolvable S] [DistribMulAction S X]
    (a : Actions C S X p N) (y : MatrixSolver.{u,v,w} C X), Charge y b →
      Invoice (f X less S a y) b

variable {f : Smaller.{u,v,w} C p N (width M)} (rec : Subcalls f b) {U : AddSubgroup M}

def divide (z : Soluble.Linear.Invariant (additiveRep D M) U) :
    Invoice (Mixed.both h s f z) b := by
  let l := h.invariant z.preserved
  let r : InvariantUnder D U := z.stable
  have t := smaller z.positive z.proper
  letI := onQuot l
  letI := onQuot r
  letI := Section.subAction l
  letI := Section.subAction r
  exact cut l r
    (rec _ t.2 D (h.quot l r) _ (restrict (Section.quotient l (Section.neutral C M)) fee))
    (rec _ t.1 D (h.part l r) _ (restrict (Section.subspace l) fee))

def permute (z : OrbitSum (additiveRep D M) U) : Invoice (Mixed.permuted h s f z) b := by
  apply blocks h z
  intro i
  let l := block_left h z i
  let r := block_right i
  letI := Section.subAction l
  letI := Section.subAction r
  have t : width (slot i) < width M :=
    lt_of_eq_of_lt (congrArg (Nat.log 2) (block_order i)) (smaller z.positive z.proper).1
  exact @rec (slot i) _ _ (Section.subAction l) t (stabilizes i) _ _ _ (Section.subAction r)
    ((h.subgroup _).part l r) (s.down (Section.subspace l)) (restrict (Section.subspace l) fee)

def dispatch [Nontrivial M] (q : Split D M N) :
    Invoice (Mixed.dispatch h s f q) b := by
  cases q with
  | cut _ z => exact divide h fee rec z
  | blocks _ z => exact permute h fee rec z
  | small limit => exact terminal fee limit

end QIso.MatrixCost

