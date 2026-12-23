import Quasigroup.MixedData

/-! Both commuting actions and the cycle identity descend at the same
time. The source group keeps its two prescribed projections. -/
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

def onQuot {H : Type*} [Group H] [DistribMulAction H M]
    (h : InvariantUnder H U) : DistribMulAction H (M ⧸ U) :=
  ((Section.neutral H M).bySpace h).act

theorem lift_quot {H : Type*} [Group H] [DistribMulAction H M]
    (h : InvariantUnder H U) (g : H) (x : M) :
    letI := onQuot h
    g • QuotientAddGroup.mk' U x = QuotientAddGroup.mk' U (g • x) :=
  ((Section.neutral H M).bySpace h).project g x

theorem Actions.part (h : Actions C D M p N) :
    letI := Section.subAction l
    letI := Section.subAction r
    Actions C D U p N := by
  letI := Section.subAction l
  letI := Section.subAction r
  exact ⟨fun c d x => Subtype.ext (h.commute c d x.val),fun x => Subtype.ext (h.killed x.val),
    h.cycle.section_of (Section.subspace r)⟩

theorem Actions.quot (h : Actions C D M p N) :
    letI := onQuot l
    letI := onQuot r
    Actions C D (M ⧸ U) p N := by
  letI := onQuot l
  letI := onQuot r
  refine ⟨?_,?_,h.cycle.section_of (Section.quotient r (Section.neutral D M))⟩
  · intro c d y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective U y
    rw [lift_quot r,lift_quot l,lift_quot l,lift_quot r,h.commute]
  intro y
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective U y
  rw [←map_nsmul,h.killed,map_zero]

variable [DistribMulAction G M] (f : Maps G C D M)

def Maps.part (t : InvariantUnder G U) :
    letI := Section.subAction l
    letI := Section.subAction r
    letI := Section.subAction t
    Maps G C D U := by
  letI := Section.subAction l
  letI := Section.subAction r
  letI := Section.subAction t
  exact ⟨f.left,f.right,fun g x => Subtype.ext (f.law g x.val)⟩

def Maps.quot (t : InvariantUnder G U) :
    letI := onQuot l
    letI := onQuot r
    letI := onQuot t
    Maps G C D (M ⧸ U) := by
  letI := onQuot l
  letI := onQuot r
  letI := onQuot t
  refine ⟨f.left,f.right,?_⟩
  intro g y
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective U y
  rw [lift_quot t,lift_quot r,lift_quot l,f.law]

end QIso.Mixed
