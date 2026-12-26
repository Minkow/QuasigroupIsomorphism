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

variable {m : 4 ≤ n}

namespace Packet
variable (B : Packet C m)

theorem lowers : Lowers (band C m) (perp O.B (band C m)) B.matrix := by
  have p : F C (site m 2) ∈ perp O.B (band C m) :=
    perp_plane (FF C _ _) (by rw [FE,if_neg (apart m (by decide))])
  have q : E C (site m 3) ∈ perp O.B (band C m) :=
    perp_plane (by rw [EF,if_neg (apart m (by decide))]) (EE C _ _)
  exact Lowers.mul
    (B.fst.lowers (band_F C m) p (perp_plane
      (O.B.flip_zero (B.Fu _)) (O.B.flip_zero (B.Eu _))))
    (B.snd.lowers (band_E C m) q (perp_plane
      (O.B.flip_zero (B.Fv _)) (O.B.flip_zero (B.Ev _))))

theorem power [Fintype K] : B.matrix ^ (Fintype.card K ^ 2) = 1 := B.lowers.exponent

end Packet

end QIso.Supplement.PolarPair
