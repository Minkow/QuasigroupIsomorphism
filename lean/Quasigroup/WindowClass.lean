import Quasigroup.WindowRoute

/-! The small-section class estimate now has only group relations
in the quotient and a single commutator condition on the kernel. -/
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

variable {d : I → G ⧸ H} {X : I → I → G ⧸ H}

structure Sites (d : I → G ⧸ H) (p : ℕ) where
  planes : Planes.System d p
  X : I → I → G ⧸ H
  arrows : Arrows d X
  covers : Covers d

variable [Finite G] (prime : p.Prime) (pg : IsPGroup p H) (spanH : H ≤ ⁅(⊤ : Subgroup G),H⁆)
    (size : 3 ≤ Fintype.card I) (D : Sites d p)
include prime pg spanH size D

theorem Sites.geometry (lift : ∀ i, QuotientGroup.mk' H (g i) = d i) :
    Geometry H p (Fintype.card I) g := by
  refine from_planes prime pg ?_ rfl ?_
  · rw [funext lift]
    exact D.planes
  intro s n h
  obtain ⟨u,t⟩ := window_tests prime pg D.planes h
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let c : Coordinates (windowAction H s n) d u D.X :=
    ⟨t,D.arrows,room size,Classical.arbitrary I⟩
  exact ⟨Window.layout c D.covers spanH lift⟩

theorem Sites.estimate {w b : ℕ} (order_le : Nat.card H ≤ 2^w)
    (ratio : w*10 ≤ (Fintype.card I)^2*b) : ClassLE H (classCap b) := by
  haveI : Fact p.Prime := ⟨prime⟩
  choose g lift using fun i => QuotientGroup.mk'_surjective H (d i)
  exact (D.geometry prime pg spanH size lift).estimate prime.one_lt (by omega) pg order_le ratio

end QIso.Weighted
