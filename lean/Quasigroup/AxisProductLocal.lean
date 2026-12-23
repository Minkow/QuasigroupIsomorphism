import Quasigroup.AxisProductCentral

/-! The joint coordinate lift kills precisely the relations needed to factor each axis. No assumption on the order of the remaining central kernel is used. -/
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

abbrev Covering (π : G →* ∀ i, C i) (a : ℕ) (i : ι) := middle (localRead π a i)

abbrev down (π : G →* ∀ i, C i) (a : ℕ) (i : ι) :
    component π a i →* Covering π a i := QuotientGroup.mk' _

def localMap (i : ι) : Covering π a i →* ((∀ i, C i) × L) :=
  QuotientGroup.lift _ ((π.prod ρ).comp (component π a i).subtype) (local_zero d central i)

theorem local_value (i : ι) (x : component π a i) :
    localMap d central i (down π a i x) = (π x.val,ρ x.val) := rfl

theorem local_range (i : ι) :
    (localMap d central i).range = (component π a i).map (π.prod ρ) := by
  ext y
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (part (localRead π a i)) w
    exact ⟨x.val,x.property,rfl⟩
  rintro ⟨x,m,rfl⟩
  exact ⟨down π a i ⟨x,m⟩,rfl⟩

theorem axes_commute [Finite G] :
    Pairwise fun i j => ∀ x y, Commute (localMap d central i x) (localMap d central j y) := by
  intro i j h x y
  obtain ⟨v,hv,e⟩ := show localMap d central i x ∈ (component π a i).map (π.prod ρ) from
    (local_range d central i).le ⟨x,rfl⟩
  obtain ⟨u,hu,k⟩ := show localMap d central j y ∈ (component π a j).map (π.prod ρ) from
    (local_range d central j).le ⟨y,rfl⟩
  rw [←e,←k,←commutatorElement_eq_one_iff_commute,←map_commutatorElement]
  exact MonoidHom.mem_ker.mp (commutator_le.mp (cross d central h) v hv u hu)

end QIso.AxisProduct

