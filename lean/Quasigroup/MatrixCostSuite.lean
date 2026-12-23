import Quasigroup.MatrixCostPrime

/-! Well-founded replay on the same decreasing width as Mixed.suite. The ambient cost of one matrix request remains valid in every recursive section. -/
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

variable [Fact p.Prime]

def descend (C : Type w) [Group C] (p N b n : ℕ) [Fact p.Prime] :
    Subcalls (suite.{u,v,w} C p N n) b := by
  intro X _ _ _ less D _ _ _ _ a y z
  rw [suite]
  exact MatrixCost.next a z (descend C p N b (width X))
termination_by n
decreasing_by assumption

variable [Finite M] [Finite D] [IsSolvable D]
    (h : Actions C D M p N) {s : MatrixSolver.{u,v,w} C M} (fee : Charge s b)

def replay : Invoice (mixed h s) b :=
  MatrixCost.next h fee (descend C p N b (width M))

theorem measured [Finite G] (x : Input G) (q : Maps G C D M) (P : Patch G M) (w : M) :
    let z := replay h fee G x q P w
    let u := mixed h s G x q P w
    z.requests ≤ u.calls ∧ z.work ≤ b*z.requests ∧
      z.work ≤ b*budget N (width M) := by
  intro z u
  exact ⟨z.fits,z.limit,z.total.trans (Nat.mul_le_mul_left _ u.within)⟩

end QIso.MatrixCost

