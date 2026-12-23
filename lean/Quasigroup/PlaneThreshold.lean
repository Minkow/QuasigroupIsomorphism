import Quasigroup.PlaneSystem
import Quasigroup.PlaneQuotient

/-! Remove the small-section pair-generation hypothesis from the
class bound using a single family of relations modulo the local kernel. -/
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

variable [Finite G] (prime : p.Prime) (pg : IsPGroup p H)
    (d : Planes.System (fun i => QuotientGroup.mk' H (g i)) p)
include prime pg d

theorem thin_pair (hi : 0 < i) (size : (Nat.card (piece H i))^2 < p^(Fintype.card I ^ 2)) :
    PairFixed H g i := by
  let b : Index 0 i := index ⟨hi,by omega⟩
  obtain ⟨n,e⟩ := slot_power prime pg b
  have k : Nat.card (Slot H b)^2 < p^(Fintype.card I ^ 2) := by
    rw [slot_order]
    exact size
  intro y z ne
  exact split_fixed (g := g) (t := b) y z (d.decompose (quotientAction H b) prime e k ne)

theorem from_planes (count : r = Fintype.card I)
    (layout : ∀ s n, (∀ j, Within s n j → Thin H p r j) →
      Nonempty ((concrete H s n).Layout g)) : Geometry H p r g where
  pair j hj h := by
    have le := Nat.pow_le_pow_right (Nat.card_pos (α := piece H j)) (show 2 ≤ 10 by decide)
    exact thin_pair prime pg d hj (by rw [←count]; exact le.trans_lt h)
  layout := layout

end QIso.Weighted
