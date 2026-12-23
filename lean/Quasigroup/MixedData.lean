import Quasigroup.SolubleOrder
import Quasigroup.MixedInput

/-! Keep the two ambient actions separate. The source group maps
to both of them without any independence or surjectivity hypothesis. -/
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

structure Actions (C D M : Type*) [Group C] [Group D] [AddCommGroup M]
    [DistribMulAction C M] [DistribMulAction D M] (p N : ℕ) : Prop where
  commute : ∀ (c : C) (d : D) (x : M), c • d • x = d • c • x
  killed : ∀ x : M, p • x = 0
  cycle : Powers (additiveRep D M) N

structure Maps (G C D M : Type*) [Group G] [Group C] [Group D] [AddCommGroup M]
    [DistribMulAction G M] [DistribMulAction C M] [DistribMulAction D M] where
  left : G →* C
  right : G →* D
  law : ∀ (g : G) (x : M), g • x = left g • right g • x

theorem Actions.central (h : Actions C D M p N) (c : C) :
    Intertwines (additiveRep D M) (DistribMulAction.toAddMonoidHom M c) :=
  fun d => AddMonoidHom.ext fun x => (h.commute c d x).symm

theorem Actions.invariant {U : AddSubgroup M} (h : Actions C D M p N)
    (t : Preserved (additiveRep D M) U) : InvariantUnder C U :=
  fun c => t _ (h.central c)

theorem Actions.subgroup (h : Actions C D M p N) (H : Subgroup D) :
    Actions C H M p N := by
  refine ⟨fun c d => h.commute c d.val,h.killed,?_⟩
  have e : additiveRep H M = (additiveRep D M).comp H.subtype := by
    ext; rfl
  rw [e]
  exact h.cycle.pull _

variable [DistribMulAction G M] (f : Maps G C D M)

def Maps.restrict (H : Subgroup G) : Maps H C D M :=
  ⟨f.left.comp H.subtype,f.right.comp H.subtype,fun g => f.law g.val⟩

include f in
theorem Maps.keeps {U : AddSubgroup M} (l : InvariantUnder C U) (r : InvariantUnder D U) :
    InvariantUnder G U := by
  intro g x m
  rw [f.law]
  exact l _ _ (r _ _ m)

def Maps.indexAction (I : Type t) [MulAction D I] : MulAction G I :=
  MulAction.compHom I f.right

theorem Maps.indices [IsSolvable D] (I : Type t) [MulAction D I] (S : List G) :
    letI := f.indexAction I
    Soluble.SolubleOn S I := by
  letI := f.indexAction I
  let e := MulAction.toPermHom D I
  haveI := solvable_of_surjective e.rangeRestrict_surjective
  have le : (groupOf S).map (MulAction.toPermHom G I) ≤ e.range := by
    rintro _ ⟨g,_,rfl⟩
    exact ⟨f.right g,Equiv.ext fun _ => rfl⟩
  exact solvable_of_solvable_injective (Subgroup.inclusion_injective le)

end QIso.Mixed
