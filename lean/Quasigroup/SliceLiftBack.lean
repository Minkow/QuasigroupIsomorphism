import Quasigroup.SliceLiftAtlas

/-! Each perfect local subgroup of the pullback maps into every derived term of the corresponding original axis. This only uses perfection and containment on the axis. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SliceLift
open Separation Subgroup InnerLayer
universe u
variable {G : Type u} [Group G] {ι : Type u} {W C : ι → Type u}
    [∀ i, Group (C i)] [∀ i, Group (W i)] {π : G →* ∀ i, C i} {z : ∀ i, W i →* C i}
    {pn : ι → ℕ} {a b p : ℕ}
set_option maxHeartbeats 960000

open Separation.Cover
variable [Finite G] [Fintype ι] [∀ i, Finite (W i)]
    (sur : Function.Surjective π) (perf : ∀ i, Perfect (⊤ : Subgroup (W i)))
include sur perf

theorem returns (i : ι) (n : ℕ) :
    Cover.image π z (stage π z) i ≤ component π n i := by
  apply ((perfect_above π z i).image (back π z)).contained
  rintro _ ⟨x,m,rfl⟩ j ne
  rw [coord,(components (up_sur π z sur) perf (stage π z)).off _ _ m _ ne,map_one]

def returnTo (sur : Function.Surjective π) (perf : ∀ i, Perfect (⊤ : Subgroup (W i)))
    (i : ι) (n : ℕ) : localGroup π z i →* component π n i :=
  ((back π z).comp (localGroup π z i).subtype).codRestrict _
    (fun x => returns sur perf _ _ ⟨x.val,x.property,rfl⟩)

theorem compatible (i : ι) (n : ℕ)
    (x : localGroup π z i) :
    read π (component π n) i (returnTo sur perf i n x) =
      z i (localMap π z i x) :=
  coord π z x.val i

end QIso.SliceLift

