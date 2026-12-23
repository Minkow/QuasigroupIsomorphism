import Quasigroup.MixedData

/-! Passing to the actual soluble image preserves all the data. This
normalization is repeated after restricting to a block or taking a quotient. -/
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

open Cross
abbrev Image (D M : Type*) [Group D] [AddCommGroup M] [DistribMulAction D M] :=
  (additiveRep D M).range

def imageAct (D M : Type*) [Group D] [AddCommGroup M] [DistribMulAction D M] :
    DistribMulAction (Image D M) M where
  smul d x := d.val.val x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero d := map_zero d.val.val
  smul_add d := map_add d.val.val

section
local instance : DistribMulAction (Image D M) M := imageAct D M

theorem image_injective (D M : Type*) [Group D] [AddCommGroup M] [DistribMulAction D M] :
    letI := imageAct D M
    Function.Injective (additiveRep (Image D M) M) := by
  letI := imageAct D M
  intro a b h
  exact Subtype.ext (Units.ext (congrArg Units.val h))

theorem image_powers (h : Powers (additiveRep D M) N) :
    Powers (additiveRep (Image D M) M) N := by
  let f := (additiveRep D M).rangeRestrict
  intro x
  obtain ⟨d,rfl⟩ := (additiveRep D M).rangeRestrict_surjective x
  change word _ (fun i : ℕ => (f d)^(i+1)) _ = _
  refine Eq.trans ?_ (h d)
  unfold word
  congr 1
  apply List.map_congr_left
  intro i _
  dsimp only
  rw [←map_pow]
  rfl

theorem Actions.image (h : Actions C D M p N) : Actions C (Image D M) M p N := by
  refine ⟨?_,h.killed,image_powers h.cycle⟩
  intro c t
  obtain ⟨d,rfl⟩ := (additiveRep D M).rangeRestrict_surjective t
  exact h.commute c d

variable [DistribMulAction G M]

def Maps.image (f : Maps G C D M) : Maps G C (Image D M) M :=
  ⟨f.left,(additiveRep D M).rangeRestrict.comp f.right,f.law⟩

end

end QIso.Mixed
