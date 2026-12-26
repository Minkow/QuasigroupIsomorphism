import Supplement.PolarPair.Separation

/-!
# Separating an elementary matrix in the repeated-root case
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

theorem two_signs (w : SL.Signed A (finRotate n) f) (a : linear C A ∈ H)
    (b : changeSigns C (first_edge m) ∈ H)
    (r : site m 1 ≠ site m 2) (s : site m 1 ≠ site m 3) :
    changeSigns C r ∈ H ∧ changeSigns C s ∈ H := by
  let L := H.comap (linear C)
  have h : A ∈ L := a
  have x : Rotation.signs K (first_edge m) ∈ L := b
  have u := Rotation.advance w h (first_edge m) r
    (successor m (by decide)) (successor m (by decide)) x
  have t : site m 2 ≠ site m 3 := apart m (by decide)
  have y := Rotation.advance w h r t (successor m (by decide)) (successor m (by decide)) u
  have v := L.mul_mem u y
  rw [Rotation.chain r t s] at v
  exact ⟨u,v⟩

theorem invert_first {i : Fin n} (r : site m 1 ≠ i) (s : site m 0 ≠ i) :
    MulAut.conj (changeSigns C r) (linear C (BlockTest.move K (first_edge m) 1)) =
      (linear C (BlockTest.move K (first_edge m) 1))⁻¹ := by
  rw [changeSigns,MulAut.conj_apply,←map_inv,←map_mul,←map_mul,←MulAut.conj_apply,
    Rotation.flip _ r s,←map_inv]
  apply congrArg (linear C)
  rw [eq_inv_iff_mul_eq_one,Steinberg.add_move,neg_add_cancel,LinearPair.zero]

namespace Packet
variable (B : Packet C m)

theorem elementary (w : SL.Signed A (finRotate n) f) (a : linear C A ∈ H)
    (b : changeSigns C (first_edge m) ∈ H) (u : B.joined ∈ H) :
    linear C (BlockTest.move K (first_edge m) 4) ∈ H := by
  have r : site m 1 ≠ site m 2 := apart m (by decide)
  have s : site m 1 ≠ site m 3 := apart m (by decide)
  obtain ⟨l,k⟩ := two_signs w a b r s
  have t := Rotation.isolate l k u (B.clear (by decide) (by decide) (first_edge m) 1).symm
    (invert_first r (apart m (by decide))) (invert_first s (apart m (by decide)))
    (B.residual_sign r s)
  rw [←map_pow,LinearPair.power,Nat.cast_ofNat] at t
  exact t

end Packet

end QIso.Supplement.PolarPair
