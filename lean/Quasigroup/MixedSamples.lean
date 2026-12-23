import Quasigroup.SearchSchedule
import Quasigroup.MixedImage

/-! A faithful image can be tested on a short additive generating list.
All membership queries still take place in the original source. -/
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

open Cross Soluble.Search

structure Samples (M : Type*) [AddCommGroup M] (a : ℕ) where
  vectors : List (Multiplicative M)
  span : groupOf vectors = ⊤
  short : vectors.length ≤ a

def Samples.ofSmall [Finite M] (h : Cross.Small M p a) : Samples M a :=
  ⟨h.generators.choose,h.generators.choose_spec.1,h.generators.choose_spec.2⟩

namespace Samples
variable (V : Samples M a) [DecidableEq M] (ρ : Rep D M)

def same (x y : D) : Bool :=
  V.vectors.all fun z => decide (act ρ x z.toAdd = act ρ y z.toAdd)

omit [DistribMulAction D M] in
theorem same_iff (faith : Function.Injective ρ) (x y : D) :
    V.same ρ x y = true ↔ x = y := by
  simp only [same,List.all_eq_true,decide_eq_true_eq]
  refine ⟨fun eq => faith (Units.ext ?_),?_⟩
  · have le : groupOf V.vectors ≤ (AddMonoidHom.toMultiplicative (act ρ x)).eqLocus
        (AddMonoidHom.toMultiplicative (act ρ y)) := by
      apply (Subgroup.closure_le _).mpr
      exact fun z m => Multiplicative.toAdd.injective (eq z m)
    rw [V.span] at le
    exact AddMonoidHom.ext fun z => congrArg Multiplicative.toAdd
      (show AddMonoidHom.toMultiplicative (act ρ x) (Multiplicative.ofAdd z) =
        AddMonoidHom.toMultiplicative (act ρ y) (Multiplicative.ofAdd z) from le (Subgroup.mem_top _))
  · rintro rfl z _
    rfl

def source (faith : Function.Injective ρ) (x : Input G) (π : G →* D)
    (onto : Function.Surjective π) (room : Nat.card G < 2^(b+1)) : Source G D b :=
  ⟨x,π,onto,V.same ρ,V.same_iff ρ faith,room⟩

end Samples

variable [DistribMulAction G M]

def Maps.actual (f : Maps G C D M) : Maps G C f.right.range M :=
  ⟨f.left,f.right.rangeRestrict,f.law⟩

theorem Maps.onto (f : Maps G C D M) :
    letI := imageAct f.right.range M
    Function.Surjective f.actual.image.right :=
  (additiveRep f.right.range M).rangeRestrict_surjective.comp f.right.rangeRestrict_surjective

end QIso.Mixed
