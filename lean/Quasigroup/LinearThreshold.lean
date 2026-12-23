import Quasigroup.PlaneThreshold
import Quasigroup.PlaneLinear
import Quasigroup.CoverClass

/-! The pair condition follows for every homomorphic image of the
special linear subgroup. The block tests are explicit four-dimensional matrices. -/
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

open Planes Planes.PlanarSL

variable {K : Type v} [Field K] [DecidableEq I]
    (π : SL K (PairIndex I) →* G ⧸ H)

theorem plane_lifts (p : ℕ) : ∃ g : I → G, ∀ i, QuotientGroup.mk' H (g i) = π (test K p i) := by
  choose g h using fun i => QuotientGroup.mk'_surjective H (π (test K p i))
  exact ⟨g,h⟩

variable [Finite G] (prime : p.Prime) (pg : IsPGroup p H)
    (lift : ∀ i, QuotientGroup.mk' H (g i) = π (test K p i))

include lift in
omit [Finite G] in
theorem lifted : Nonempty (Planes.System (fun i => QuotientGroup.mk' H (g i)) p) := by
  rw [show (fun i => QuotientGroup.mk' H (g i)) = (fun i => π (test K p i)) from funext lift]
  exact ⟨(system K I p).map π⟩

include lift prime pg

theorem small_pair (hi : 0 < i) (size : (Nat.card (piece H i))^2 < p^(Fintype.card I ^ 2)) :
    PairFixed H g i := by
  obtain ⟨b⟩ := lifted π lift
  exact thin_pair prime pg b hi size

theorem with_coordinates
    (layout : ∀ s n, (∀ j, Within s n j → Thin H p (Fintype.card I) j) →
      Nonempty ((concrete H s n).Layout g)) :
    Geometry H p (Fintype.card I) g := by
  obtain ⟨b⟩ := lifted π lift
  exact from_planes prime pg b rfl layout

theorem with_blocks
    (layout : ∀ s n, (∀ j, Within s n j → Thin H p (Fintype.card I) j) →
      Nonempty ((concrete H s n).Layout g)) {w b : ℕ} (pos : 0 < Fintype.card I)
    (room : Nat.card H ≤ 2^w) (ratio : w*10 ≤ (Fintype.card I)^2*b) :
    ClassLE H (classCap b) := by
  haveI : Fact p.Prime := ⟨prime⟩
  exact (with_coordinates π prime pg lift layout).estimate prime.one_lt pos pg room ratio

end QIso.Weighted
