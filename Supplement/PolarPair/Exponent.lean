import Supplement.PolarPair.Band

/-!
# The square of the field order kills the packet
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}
open Trim
variable {n : ℕ} {C : Chart O n} {i j : Fin n}
open Steinberg BlockTest.Standard
attribute [local instance] naturalAction
variable {A : Matrix.SpecialLinearGroup (Fin n) K} {σ : Equiv.Perm (Fin n)} {f : Fin n → Kˣ}
  {room : 5 ≤ Fintype.card (Fin n)}

variable {m : 5 ≤ n}

namespace Packet
variable (B : Packet C m)

theorem lowers : Lowers (band C m) (perp O.B (band C m)) B.matrix := by
  have p : F C (site m 2) ∈ perp O.B (band C m) :=
    perp_plane (FF C _ _) (by rw [FE,if_neg (apart m (by decide))])
  have q : E C (site m 4) ∈ perp O.B (band C m) :=
    perp_plane (by rw [EF,if_neg (apart m (by decide))]) (EE C _ _)
  refine Lowers.mul (Lowers.mul ?_ ?_) (Lowers.mul (Lowers.mul ?_ ?_) ?_)
  · exact B.fst.lowers (band_F C m) p (tail_band C _ _)
  · exact B.minus.slide.lowers (band_F C m) p
      (perp_plane (FF C _ _) (by rw [FE,if_neg (apart m (by decide))]))
  · exact B.snd.lowers (band_E C m) q (tail_band C _ _)
  · exact B.long.slide.lowers (band_E C m) q (Submodule.zero_mem _)
  exact B.plus.slide.lowers (band_E C m) q
    (perp_plane (by rw [EF,if_neg (apart m (by decide))]) (EE C _ _))

theorem power [Fintype K] : B.matrix ^ (Fintype.card K ^ 2) = 1 := B.lowers.exponent

end Packet

end QIso.Supplement.PolarPair
