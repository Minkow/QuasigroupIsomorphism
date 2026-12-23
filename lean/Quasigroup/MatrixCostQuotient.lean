import Quasigroup.MatrixCostBill

/-! A failed quotient incurs only the top bill. On success the second invoice uses the original compressed list, stabilizer and subspace target. -/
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

variable [Finite G] {a e : ℕ} {U : AddSubgroup M} (P : Patch G M) (w : M)
    (h : InvariantUnder G U) (top : P.Upper w h a) (bot : P.Lower h e)

def splitBill (hi : letI := (P.bySpace h).act; Bill top.calls b)
    (lo : letI := P.subaction h
          ∀ S gen v, Bill (bot S gen v).calls b) :
    Bill (P.countedSplit w h top bot).calls b := by
  letI := (P.bySpace h).act
  rcases top with ⟨⟨ans,ok⟩,cnt,le⟩
  cases ans with
  | no => exact hi
  | yes g T =>
    letI := P.subaction h
    exact hi.add (lo _ _ _)

end QIso.MatrixCost

