import Quasigroup.AxisProductLocal

/-! A homomorphism from the product of internal central covers to the joint natural and module action. The first coordinate is the product of the central maps. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisProduct
open Gluing Tensor AxisSteps Subgroup Separation InnerLayer SliceLift
universe u v w t i j
variable {G : Type u} [Group G] {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {L : Type v} [Group L] {ρ : G →* L}
    {a b m p : ℕ} {pn : ι → ℕ} (d : Chart π pn a b)
    (central : ⁅finalPart G a,π.ker⁆ ≤ ρ.ker)
set_option maxHeartbeats 1180000
set_option synthInstance.maxSize 8300

variable [Finite G] [Fintype ι]

def diagram : (∀ i, Covering π a i) →* ((∀ i, C i) × L) :=
  MonoidHom.noncommPiCoprod (localMap d central) (axes_commute d central)

def motion : (∀ i, Covering π a i) →* L := (MonoidHom.snd _ _).comp (diagram d central)

def natural (π : G →* ∀ i, C i) (a : ℕ) : (∀ i, Covering π a i) →* ∀ i, C i :=
  Pi.monoidHom fun i => (roof π a i).comp (Pi.evalMonoidHom _ i)

theorem single (i : ι) (x : component π a i) :
    diagram d central (Pi.mulSingle i (down π a i x)) = (π x.val,ρ x.val) := by
  rw [diagram,MonoidHom.noncommPiCoprod_mulSingle,local_value]

theorem run :
    (MonoidHom.fst _ _).comp (diagram d central) = natural π a := by
  apply MonoidHom.pi_ext
  intro i w
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (part (localRead π a i)) w
  change (diagram d central (Pi.mulSingle i (down π a i x))).1 = _
  rw [single]
  funext j
  change π x.val j = roof π a j (Pi.mulSingle i (down π a i x) j)
  by_cases e : i = j
  · subst j; rw [Pi.mulSingle_eq_same]; rfl
  rw [Pi.mulSingle_eq_of_ne (Ne.symm e),map_one]
  exact (components d.full d.perfect a).off i _ x.property j e

theorem value (w : ∀ i, Covering π a i) :
    diagram d central w = (natural π a w,motion d central w) :=
  Prod.ext (DFunLike.congr_fun (run d central) w) rfl

end QIso.AxisProduct

