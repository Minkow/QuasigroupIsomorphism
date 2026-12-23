import Quasigroup.PlaneSystem
import Quasigroup.CornerTest

/-! Pass from half-plane tests to whole rotations, then recover
the projections with the two integer coefficients. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Planes
universe u v w z
variable {I : Type u} {K : Type v}

local notation "End" => AddMonoid.End
variable {D : Type w} {M : Type z} [AddCommGroup M]
    {a : D → End M} {r : K → End M} {v : M}

variable {C : Type w} [Group C] {p d : ℕ} {t : I → C}

open Corners

namespace System
variable (b : System t p)
include b

theorem relative (i : I) : t i = (b.half (true,i))⁻¹*b.half (false,i) := by
  rw [←b.whole,inv_mul_cancel_left]

theorem together (i j : I) : Commute (t i) (t j) := by
  rw [b.relative i,b.relative j]
  apply Commute.mul_left
  · exact Commute.mul_right (b.axes _ _).inv_inv (b.axes _ _).inv_left
  exact Commute.mul_right (b.axes _ _).inv_right (b.axes _ _)

theorem all_pow {n : ℕ} (h : ∀ i, b.half i^n = 1) (i : I) : t i^n = 1 := by
  rw [b.relative i,(b.axes _ _).inv_left.mul_pow,inv_pow,h,h,inv_one,mul_one]

theorem choose_scalar (ρ : C →* End M) (prime : p.Prime) (order : Nat.card M = p^d)
    (mix : ∀ i j, i ≠ j → MixedZero ρ (t i) (t j)) : ∃ z, Tests ρ t z := by
  have dead : (Nat.card M : End M) = 0 := by
    apply AddMonoidHom.ext
    intro x
    rw [AddMonoid.End.natCast_apply]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard x)
  rcases b.law with ⟨ne,u⟩|⟨ne,u⟩
  · have co : Nat.Coprime 4 (Nat.card M) := by
      rw [order]
      exact (((Nat.coprime_primes Nat.prime_two prime).mpr ne).pow_right _).pow_left 2
    have e : ∀ i, t i*t i = 1 :=
      fun i => by rw [←pow_two,b.all_pow (fun j => by rw [pow_two,u])]
    exact ⟨Nat.gcdA 4 (Nat.card M),b.together,mix,fun i => involution_mask ρ (e i) (by
      simpa only [Nat.cast_ofNat] using inverted dead co)⟩
  have co : Nat.Coprime 3 (Nat.card M) := by
    rw [order]
    exact ((Nat.coprime_primes Nat.prime_three prime).mpr ne).pow_right _
  have e : ∀ i, t i*t i*t i = 1 :=
    fun i => by rw [←pow_two,←pow_succ,b.all_pow (fun j => by rw [pow_succ,pow_two,u])]
  exact ⟨Nat.gcdA 3 (Nat.card M),b.together,mix,fun i => cubic_mask ρ (e i) (by
    simpa only [Nat.cast_ofNat] using inverted dead co)⟩

theorem mixed {i j : I} (ρ : C →* End M)
    (decomp : ∀ x : M, ∃ y z : M, ρ (t i) y = y ∧ ρ (t j) z = z ∧ y+z = x) :
    MixedZero ρ (t i) (t j) := by
  have c := (((b.together i j).map ρ).sub_left (Commute.one_left _)).sub_right
    (Commute.one_right _)
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y,z,a,b,rfl⟩ := decomp x
  have ey : (ρ (t i)-1) y = 0 := sub_eq_zero.mpr a
  have ez : (ρ (t j)-1) z = 0 := sub_eq_zero.mpr b
  rw [map_add,AddMonoid.End.zero_apply]
  suffices ((ρ (t i)-1)*(ρ (t j)-1)) y = 0 by
    rw [this,zero_add]
    change (ρ (t i)-1) ((ρ (t j)-1) z) = 0
    rw [ez,map_zero]
  rw [c.eq]
  change (ρ (t j)-1) ((ρ (t i)-1) y) = 0
  rw [ey,map_zero]

end System

end QIso.Planes
