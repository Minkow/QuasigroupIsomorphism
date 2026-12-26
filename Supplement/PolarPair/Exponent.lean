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

variable {m : 8 ≤ n}

namespace Packet
variable (B : Packet C m)

theorem lowers : Lowers (band C) (perp O.B (band C)) B.matrix := by
  have z := band_E C (i := site m 4) (by change 4 ≤ 4; decide)
  have q := band_F C (i := site m 2) (by change 2 ≤ 2; decide) (by change 2 < 4; decide)
  refine Lowers.mul (Lowers.mul (Lowers.mul ?_ ?_) ?_) ?_
  · apply Lowers.prod
    intro g u
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp u
    have k := band_E C (i := last m i) (by change 4 ≤ 6+i.val; omega)
    exact (B.slides i).lowers k (band_ortho C k) (tail_band C _)
  · exact B.minus.slide.lowers q (band_ortho C q)
      (band_ortho C (band_F C (by change 2 ≤ 3; decide) (by change 3 < 4; decide)))
  · exact B.long.slide.lowers z (band_ortho C z) (Submodule.zero_mem _)
  exact B.plus.slide.lowers z (band_ortho C z)
    (band_ortho C (band_E C (by change 4 ≤ 5; decide)))

theorem power [Fintype K] : B.matrix ^ (Fintype.card K ^ 2) = 1 := B.lowers.exponent

end Packet

end QIso.Supplement.PolarPair
