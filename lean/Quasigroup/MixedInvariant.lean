import Quasigroup.MixedProblem
import Quasigroup.MixedParts

/-! Solve the quotient first. Restrict the same two homomorphisms to
the subgroup returned by that computation and solve in the subspace. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Mixed
open Short Schreier Glue Gluing Tensor Soluble.Linear
universe u v w r t
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {C : Type w} [Group C] {D : Type r} [Group D]
    [DistribMulAction C M] [DistribMulAction D M]
    {p a b N : ℕ}

variable {U : AddSubgroup M} (l : InvariantUnder C U) (r : InvariantUnder D U)

abbrev QuotientProgram (N : ℕ) :=
  letI := onQuot l
  letI := onQuot r
  Program.{u,v,w,r} C D (M ⧸ U) N

abbrev SubspaceProgram (N : ℕ) :=
  letI := Section.subAction l
  letI := Section.subAction r
  Program.{u,v,w,r} C D U N

variable [Finite M]

def cut (up : QuotientProgram.{u} l r N) (down : SubspaceProgram.{u} l r N) :
    Program.{u,v,w,r} C D M N := by
  intro J _ _ _ x f P w
  let t := f.keeps l r
  letI := onQuot l
  letI := onQuot r
  letI := (P.bySpace t).act
  let y := up J x (f.quot l r t) (P.bySpace t).descend (QuotientAddGroup.mk' U w)
  apply Patch.Counted.widen (a := budget N (width (M ⧸ U)) + budget N (width U)) _
    (additive (width_split U))
  apply P.countedSplit w t y
  letI := Section.subAction l
  letI := Section.subAction r
  letI := P.subaction t
  intro T gen
  let H := P.through t
  let k := (f.restrict H).part l r (fun g => t g.val)
  exact down H (x.sub H T gen) k (P.restricted t)

end QIso.Mixed
