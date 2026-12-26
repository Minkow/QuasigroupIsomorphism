import Supplement.PolarPair.SignSupport
import Supplement.PolarPair.Exponent

/-!
# Recovering the semisimple part of the second generator

The field-order square kills both the packet and an elementary
matrix. In the repeated-root case a diagonal supplies the
semisimple factor.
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

def joined := linear C (BlockTest.move K (first_edge m) 1) * B.matrix

def second (p : 5 ≤ Fintype.card (Fin n)) := changeSigns C p (first_edge m) * B.joined

theorem second_mem (p : 5 ≤ Fintype.card (Fin n)) : B.second p ∈ Recognition.Derived O := by
  have k : 4 < n := by omega
  exact (Recognition.Derived O).mul_mem (linear_mem C k _)
    ((Recognition.Derived O).mul_mem (linear_mem C k _) B.mem)

theorem separate [Fintype K] (p : 5 ≤ Fintype.card (Fin n)) (q : B.second p ∈ H) :
    changeSigns C p (first_edge m) ∈ H ∧ B.joined ∈ H := by
  have b := B.clear (by decide) (by decide) (first_edge m) 1
  have t := (Rotation.same (K := K) p (first_edge m) 1).map (linear C)
  have e : (-1 : Kˣ) ^ Fintype.card K = -1 :=
    Units.ext (by rw [Units.val_pow_eq_pow_val,FiniteField.pow_card])
  have x := H.pow_mem q (Fintype.card K ^ 2)
  have a : Commute (changeSigns C p (first_edge m)) B.joined := t.mul_right (B.packet_sign p)
  rw [second,a.mul_pow,joined,b.symm.mul_pow,B.power,mul_one,
    changeSigns,Rotation.signs,←map_pow,←map_pow,sq,pow_mul,pow_mul (BlockTest.move K _ _),
    ←LinearPair.torus_pow,←LinearPair.torus_pow,e,e,LinearPair.power,
    FiniteField.cast_card_eq_zero,LinearPair.zero,one_pow,map_one,mul_one] at x
  exact ⟨x,(H.mul_mem_cancel_left x).mp q⟩

theorem regular [Fintype K] (u : Kˣ) (sq : (u : K)^2 ≠ 4)
    (q : linear C (Rotation.rot (first_edge m).symm (u : K)) * B.matrix ∈ H) :
    linear C (Rotation.rot (first_edge m).symm (u : K)) ∈ H ∧ B.matrix ∈ H := by
  have x := H.pow_mem q (Fintype.card K ^ 2)
  rw [(B.rotation _).mul_pow,B.power,mul_one,←map_pow,Rotation.recover _ u.ne_zero sq] at x
  exact ⟨x,(H.mul_mem_cancel_left x).mp q⟩

end Packet

end QIso.Supplement.PolarPair
