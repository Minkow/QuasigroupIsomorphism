import Quasigroup.CoverEndpoint
import Quasigroup.SmallScreen

/-! On any group of slices sharing a characteristic, the kernel of the product projection is a group of that prime power order in the finite case. No commutativity of the slices is assumed. -/
noncomputable section
set_option autoImplicit false
namespace QIso.SliceLift
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {ι : Type u} {W : ι → Type u} [∀ i, Group (W i)]
    {π : G →* ∀ i, W i} {P : ι → Subgroup G} (c : Slices π P)
    {s : Finset ι} {p q : ℕ} (pg : ∀ i ∈ s, IsPGroup p (P i ⊓ π.ker : Subgroup G))
set_option maxHeartbeats 760000

abbrev view (π : G →* ∀ i, W i) (P : ι → Subgroup G) (s : Finset ι) :=
  π.comp (s.sup P).subtype

include c pg in
theorem joint : IsPGroup p (s.sup P ⊓ π.ker : Subgroup G) := by
  classical
  rw [c.split]
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact IsPGroup.of_bot
  | @insert i s ni ih =>
    rw [Finset.sup_insert]
    haveI := c.normal i
    exact (pg i (Finset.mem_insert_self ..)).to_sup_of_normal_left
      (ih fun j h => pg j (Finset.mem_insert_of_mem h))

include c pg in
theorem kernel : IsPGroup p (view π P s).rangeRestrict.ker := by
  let H := (view π P s).rangeRestrict.ker
  let f := (s.sup P).subtype.comp H.subtype
  have h (g : H) : f g ∈ s.sup P ⊓ π.ker :=
    ⟨g.val.property,MonoidHom.mem_ker.mpr
      (congrArg Subtype.val (MonoidHom.mem_ker.mp g.property))⟩
  exact (joint c pg).of_injective (f.codRestrict _ h) fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun x : ↥(s.sup P ⊓ π.ker) => x.val) e))

end QIso.SliceLift

