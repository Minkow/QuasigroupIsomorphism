import Quasigroup.MatrixCostQuotient

/-! Follow the quotient and invariant subspace programs at precisely the arguments supplied by Mixed.cut. -/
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

variable {U : AddSubgroup M} (l : InvariantUnder C U) (r : InvariantUnder D U)
   [Finite M] {up : QuotientProgram.{u} l r N} {down : SubspaceProgram.{u} l r N}

def cut (upper : letI := onQuot l; letI := onQuot r; Invoice up b)
    (lower : letI := Section.subAction l; letI := Section.subAction r; Invoice down b) :
    Invoice (Mixed.cut l r up down) b := by
  intro J _ _ _ x f P w
  let t := f.keeps l r
  letI := onQuot l
  letI := onQuot r
  letI := (P.bySpace t).act
  let y := up J x (f.quot l r t) (P.bySpace t).descend (QuotientAddGroup.mk' U w)
  let a := upper J x (f.quot l r t) (P.bySpace t).descend (QuotientAddGroup.mk' U w)
  letI := Section.subAction l
  letI := Section.subAction r
  letI := P.subaction t
  let H := P.through t
  let k := (f.restrict H).part l r (fun g => t g.val)
  exact splitBill P w t y (e := budget N (width U))
    (fun T gen => down H (x.sub H T gen) k (P.restricted t)) a
    (fun T gen => lower H (x.sub H T gen) k (P.restricted t))

end QIso.MatrixCost

