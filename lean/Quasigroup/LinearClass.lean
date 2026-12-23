import Quasigroup.PlaneSites

/-! A class theorem with the ordinary special linear group on any
finite set of labels. There are no hypotheses about actions of small sections. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Weighted
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {x y z : G}

variable {H : Subgroup G} [H.Normal] {i j k n s : ℕ}

variable {p r : ℕ}

open Corners
variable {I : Type w} [Fintype I] {g : I → G}

local notation "End" => AddMonoid.End
variable {t : Index s n}

open Planes.PlanarSL BlockTest.Standard Matrix
variable {N : Type*} [Fintype N] [DecidableEq N] {K : Type v} [Field K]
    {m b a : ℕ}

def regroupSL (K : Type v) [Field K] (size : Fintype.card N = 4*m) :
    Full K (Fin m) ≃* SpecialLinearGroup N K :=
  letI : DecidableEq (Fin m) := fun _ _ => Classical.propDecidable _
  BlockTest.Standard.reindex K (Fintype.equivOfCardEq (by
    rw [size,Fintype.card_sigma]
    simp [J,Four,Nat.mul_comm]))

variable [Finite G] [Fact p.Prime] [CharP K p] (size : Fintype.card N = 4*m)
    (pg : IsPGroup p H) (spans : H ≤ ⁅(⊤ : Subgroup G),H⁆)
    (large : 3 ≤ m) (order : Nat.card H ≤ 2^a) (ratio : a*10 ≤ m^2*b)

include size pg spans large order ratio in
theorem linear_class (f : SpecialLinearGroup N K →* G ⧸ H) (epi : Function.Surjective f) :
    ClassLE H (classCap b) := by
  let e := regroupSL K size
  apply epimorphic K (Fin m) p (f.comp e.toMonoidHom) pg spans
    (by rwa [Fintype.card_fin]) order (by rwa [Fintype.card_fin])
  exact epi.comp e.surjective

variable {W : Type*} [Group W]

include size large ratio in
theorem extension_class (π : G →* W) (sur : Function.Surjective π)
    (f : SpecialLinearGroup N K →* W) (epi : Function.Surjective f)
    (pgrp : IsPGroup p π.ker) (span : π.ker ≤ ⁅(⊤ : Subgroup G),π.ker⁆)
    (mass : Nat.card π.ker ≤ 2^a) : ClassLE π.ker (classCap b) := by
  let e := (QuotientGroup.quotientKerEquivOfSurjective π sur).symm
  exact linear_class size pgrp span large mass ratio (e.toMonoidHom.comp f)
    (e.surjective.comp epi)

end QIso.Weighted
