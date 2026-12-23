import Quasigroup.MatrixTable
import Quasigroup.MixedProblem
import Quasigroup.FlagInheritance
import Quasigroup.AffineQuotient

/-! The translation image of the kernel need only be invariant under
the current projection. Take sections after restricting the group. -/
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

variable {Y : Type v} [AddCommGroup Y] [DistribMulAction C Y] [DistribMulAction G Y]
  {π : G →* C} (eq : ∀ (g : G) (y : Y), g • y = π g • y) (P : Patch G Y)

include eq in
theorem fixes : Patch.Quiet π.rangeRestrict Y := by
  refine ⟨π.rangeRestrict_surjective,?_⟩
  intro g m y
  have e : π g = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp m)
  rw [eq,e,one_smul]

abbrev transSpace := (fixes eq).image P
abbrev projectedPatch := (fixes eq).reduce P

include eq in
theorem under_range : InvariantUnder π.range (transSpace eq P) := by
  intro c y m
  obtain ⟨g,rfl⟩ := π.rangeRestrict_surjective c
  change π g • y ∈ _
  rw [←eq]
  exact (fixes eq).stable P _ _ m

def projectSection : letI := (projectedPatch eq P).act
    Section π.range Y (Y ⧸ transSpace eq P) := by
  letI := (projectedPatch eq P).act
  refine {
    rel := fun x y => QuotientAddGroup.mk' (transSpace eq P) x = y
    zero := map_zero _
    sub := ?_
    equiv := ?_
    unique := fun a b => a.symm.trans b
    onto := QuotientAddGroup.mk'_surjective _ }
  · rintro _ _ _ _ rfl rfl
    exact map_sub _ _ _
  rintro c y _ rfl
  obtain ⟨g,rfl⟩ := π.rangeRestrict_surjective c
  change (QuotientAddGroup.mk' (transSpace eq P)) (π g • y) = _
  rw [←eq]
  exact ((projectedPatch eq P).project g y).symm

def finalSection (R : Section C M Y) : letI := (projectedPatch eq P).act
    Section π.range M (Y ⧸ transSpace eq P) := by
  letI := (projectedPatch eq P).act
  exact (R.restrict π.range).trans (projectSection eq P)

omit [DistribMulAction G Y] in
theorem killed (R : Section C M Y) (k : ∀ x : M, p • x = 0) (y : Y) : p • y = 0 := by
  obtain ⟨x,h⟩ := R.onto y
  have e := R.nsmul h p
  rw [k] at e
  exact R.unique e R.zero

end QIso.Mixed
