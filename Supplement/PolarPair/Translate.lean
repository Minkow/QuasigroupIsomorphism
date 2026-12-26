import Supplement.PolarPair.Band
import Supplement.PolarPair.Shift

/-!
# The first three translates lower the same filtration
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

variable {m : 16 ≤ n} {s : ℕ}
namespace Packet
variable (B : Packet C m)

theorem lowers (w : Weights (LinearPair.std K room) A (finRotate n) f)
    (a : s ≤ 2) : Lowers (band C) (perp O.B (band C)) (rotateBy C A s B.matrix) := by
  obtain ⟨b,t⟩ := weight_power w s
  have iso := linear_iso C (by omega) (A^s)
  have e (i : Fin n) (l : 8 ≤ i.val) (u : i.val ≤ 13) :
      linear C (A^s) (E C i) ∈ band C := by
    rw [on_E C t]
    apply (band C).smul_mem
    apply band_E
    rw [shifted (by omega)]
    omega
  have r (i : Fin n) (l : 4 ≤ i.val) (u : i.val ≤ 5) :
      linear C (A^s) (F C i) ∈ band C := by
    rw [on_F C t]
    apply (band C).smul_mem
    apply band_F <;> rw [shifted (by omega)] <;> omega
  have z := e (site m 8) (by change 8 ≤ 8; decide) (by change 8 ≤ 13; decide)
  have q := r (site m 4) (by change 4 ≤ 4; decide) (by change 4 ≤ 5; decide)
  rw [matrix,map_mul,map_mul,map_mul]
  refine Lowers.mul (Lowers.mul (Lowers.mul ?_ ?_) ?_) ?_
  · rw [four,map_list_prod]
    apply Lowers.prod
    intro g u
    obtain ⟨v,l,rfl⟩ := List.mem_map.mp u
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp l
    have k := e (last m i) (by change 8 ≤ 10+i.val; omega) (by change 10+i.val ≤ 13; omega)
    exact ((B.slides i).conj iso).lowers k (band_ortho C k)
      (by rw [tail_fixed]; exact tail_band C _)
  · exact (B.minus.slide.conj iso).lowers q (band_ortho C q)
      (band_ortho C (r (site m 5) (by change 4 ≤ 5; decide) (by change 5 ≤ 5; decide)))
  · exact (B.long.conj iso).slide.lowers z (band_ortho C z) (Submodule.zero_mem _)
  exact (B.plus.slide.conj iso).lowers z (band_ortho C z)
    (band_ortho C (e (site m 9) (by change 8 ≤ 9; decide) (by change 9 ≤ 13; decide)))

theorem power [Fintype K] (w : Weights (LinearPair.std K room) A (finRotate n) f) :
    B.matrix ^ (Fintype.card K ^ 2) = 1 := by
  have t := (B.lowers w (by decide : 0 ≤ 2)).exponent
  rwa [shift_zero] at t

end Packet

end QIso.Supplement.PolarPair
