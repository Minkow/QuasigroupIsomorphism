import Quasigroup.MixedChildren
import Quasigroup.MixedTerminal
import Quasigroup.MixedImage

/-! The three exits of the soluble linear estimate give a complete
step for commuting actions. The choice of a splitting witness is isolated here. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Mixed
open Short Schreier Glue Gluing Tensor Soluble.Linear
universe u v w r t
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {C : Type w} [Group C] {D : Type v} [Group D]
    [DistribMulAction C M] [DistribMulAction D M]
    {p a b N : ℕ}

variable [Finite M] [Finite D] [IsSolvable D]
    (h : Actions C D M p N) (solve : MatrixSolver.{u,v,w} C M)

inductive Split (D : Type v) [Group D] (M : Type v) [AddCommGroup M] [Finite M]
    [DistribMulAction D M] (N : ℕ)
  | cut (U : AddSubgroup M) (stable : Soluble.Linear.Invariant (additiveRep D M) U)
  | blocks (U : AddSubgroup M) (sum : OrbitSum (additiveRep D M) U)
  | small (limit : Nat.card D ≤ maxImage N (width M))

def inspect [Nontrivial M] (faith : Function.Injective (additiveRep D M)) :
    Split D M N := by
  by_cases l : ∃ U, Soluble.Linear.Invariant (additiveRep D M) U
  · exact .cut _ l.choose_spec
  by_cases r : ∃ U, OrbitSum (additiveRep D M) U
  · exact .blocks _ r.choose_spec
  have no : ¬ Breaks (additiveRep D M) := not_or.mpr ⟨l,r⟩
  exact .small ((dichotomy faith ⟨h.killed,width_small M⟩ h.cycle).resolve_left no)

variable (ih : Smaller.{u,v,w} C p N (width M))

def dispatch [Nontrivial M] : Split D M N → Program.{u,v,w,v} C D M N
  | .cut _ stable => both h solve ih stable
  | .blocks _ sum => permuted h solve ih sum
  | .small limit => last limit solve

def step {E : Type r} [Group E] [Finite E] [IsSolvable E] [DistribMulAction E M]
    (a : Actions C E M p N) (s : MatrixSolver.{u,v,w} C M)
    (rec : Smaller.{u,v,w} C p N (width M)) :
    Program.{u,v,w,r} C E M N := by
  by_cases t : Subsingleton M
  · exact zero
  haveI : Nontrivial M := not_subsingleton_iff_nontrivial.mp t
  letI := imageAct E M
  haveI : Finite (Image E M) := Finite.of_surjective _ (additiveRep E M).rangeRestrict_surjective
  haveI : IsSolvable (Image E M) := solvable_of_surjective
    (additiveRep E M).rangeRestrict_surjective
  let q := dispatch a.image s rec (inspect a.image (image_injective E M))
  exact fun J _ _ _ x f => q J x f.image

end QIso.Mixed
