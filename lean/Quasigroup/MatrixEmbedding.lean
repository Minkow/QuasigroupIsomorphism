import Quasigroup.MatrixImage
import Quasigroup.AffineSeries

/-! Subgroups and subgroups of subgroups are handled uniformly by an
embedding. There is no assumption that the section extends to the ambient group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Mixed
open Short Schreier Glue Gluing Gluing.Calls Tensor
universe u v w r t
variable {J : Type w} [Group J] {C : Type w} [Group C]
  {M Y : Type v} [AddCommGroup M] [AddCommGroup Y]
  [DistribMulAction C M] [DistribMulAction J Y]
  {π : J →* C} {D E : AddSubgroup M} {n : ℕ}

abbrev Embedded (C : Type w) [Group C] (M : Type v) [AddCommGroup M]
    [DistribMulAction C M] :=
  ∀ (J : Type w) [Group J] [Finite J], Input J → ∀ π : J →* C, Function.Injective π →
    letI := DistribMulAction.compHom M π
    ∀ (Y : Type v) [AddCommGroup Y] [Finite Y] [DistribMulAction J Y], Section J M Y →
      ∀ (P : Patch J Y) (w : Y), P.Solution w

def Embedded.image (solve : Embedded C M) : ImageSolver C M :=
  fun H _ x => solve H x H.subtype H.subtype_injective

abbrev Within (π : J →* C) (M Y : Type v) [AddCommGroup M] [AddCommGroup Y]
    [DistribMulAction C M] [DistribMulAction J Y] :=
  letI := DistribMulAction.compHom M π
  Section J M Y

variable (R : Within π M Y)

def Embedded.factor [Finite J] [Finite Y] (solve : Embedded C M)
    (x : Input J) (inj : Function.Injective π) (R : Within π M Y) : Solver J Y := by
  letI := DistribMulAction.compHom M π
  intro S P w
  let i := (groupOf S).subtype
  let y := solve _ (x.localize S) (π.comp i) (inj.comp (groupOf S).subtype_injective)
    Y (R.restrict (groupOf S)) P w
  exact listReply y.val y.property

def onEmbedding {X : Type v} [AddCommGroup X] [DistribMulAction C X]
    (π : J →* C) (T : Section C M X) :
    letI := DistribMulAction.compHom M π
    letI := DistribMulAction.compHom X π
    Section J M X := by
  letI := DistribMulAction.compHom M π
  letI := DistribMulAction.compHom X π
  exact ⟨T.rel,T.zero,T.sub,fun g => T.equiv (π g),T.unique,T.onto⟩

theorem embeddingStable (π : J →* C) (h : InvariantUnder C D) :
    letI := DistribMulAction.compHom M π
    InvariantUnder J D :=
  fun g => h (π g)

omit [DistribMulAction C M] in
theorem full_image {X : Type v} [AddCommGroup X] [DistribMulAction J X]
    (R : Section J X Y) (F : ℕ → AddSubgroup X) (top : F 0 = ⊤) (bot : F n = ⊥) :
    R.image (F 0) = ⊤ ∧ R.image (F n) = ⊥ := by
  rw [top,bot,R.image_top,R.image_bot]
  exact ⟨rfl,rfl⟩

end QIso.Mixed
