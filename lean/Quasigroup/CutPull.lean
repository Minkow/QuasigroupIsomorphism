import Quasigroup.CutSection
import Quasigroup.CutStabilizer

/-! Pull a direct product decomposition back through a quotient. The new kernel is exactly the previous kernel and the index is unchanged. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

variable {Y : Type w} [Group Y] (f : G →* W) (D : Subgroup W) (e : D ≃* Y)
  (onto : Function.Surjective f) (ok : IsSolvable f.ker)

def restrictMap : D.comap f →* D :=
  (f.comp (D.comap f).subtype).codRestrict D (fun x => x.property)

include onto in
theorem restrict_onto : Function.Surjective (restrictMap f D) := by
  intro x
  obtain ⟨g,a⟩ := onto x.val
  exact ⟨⟨g,show f g ∈ D from a.symm ▸ x.property⟩,Subtype.ext a⟩

def pullMap : D.comap f →* Y := e.toMonoidHom.comp (restrictMap f D)

theorem pull_ker (x : D.comap f) : x ∈ (pullMap f D e).ker ↔ x.val ∈ f.ker := by
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
  change e (restrictMap f D x) = 1 ↔ _
  rw [map_eq_one_iff e e.injective]
  exact ⟨fun z => congrArg Subtype.val z,fun z => Subtype.ext z⟩

theorem pull_image : (pullMap f D e).ker.map (D.comap f).subtype = f.ker := by
  apply le_antisymm
  · rintro _ ⟨x,h,rfl⟩
    exact (pull_ker f D e x).mp h
  intro x h
  exact ⟨⟨x,ker_le_comap _ _ h⟩,(pull_ker f D e _).mpr h,rfl⟩

def pullEquiv : (pullMap f D e).ker ≃* f.ker :=
  ((pullMap f D e).ker.equivMapOfInjective _ (D.comap f).subtype_injective).trans
    (MulEquiv.subgroupCongr (pull_image f D e))

def pulled (onto : Function.Surjective f) (ok : IsSolvable f.ker) : Section G Y where
  domain := D.comap f
  map := pullMap f D e
  onto := e.surjective.comp (restrict_onto f D onto)
  small := solvable_of_solvable_injective (f := (pullEquiv f D e).toMonoidHom)
    (pullEquiv f D e).injective

include onto ok in
theorem pulled_price : (pulled f D e onto ok).domain.index = D.index :=
  index_comap_of_surjective D onto

variable {f} [Finite G] [H.Normal]

def residualEquiv (a : H.index ≤ m) :
    residual m (⊤ : Subgroup G) ≃* residual m (⊤ : Subgroup H) :=
  (MulEquiv.subgroupCongr (project_kernel a)).trans
    ((residual m (⊤ : Subgroup H)).equivMapOfInjective _ H.subtype_injective).symm

end QIso.Cut

