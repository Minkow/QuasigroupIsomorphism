import Quasigroup.InternalTests
import Quasigroup.CharNil
import Quasigroup.FiniteJacobson

/-! A flag-free radical computation. The action may be any faithful
representation. The procedure never needs a composition flag or a
semisimple quotient as input. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DirectRadical
open Polynomial
universe u v w
variable {R : Type u} [Ring R] {F : Type v} [Field F] {ν : Type w}
    [Fintype ν] [DecidableEq ν] (ρ : R →+* Matrix ν ν F)

open Multiplicity
variable [Finite R] (faithful : Function.Injective ρ)
include faithful

theorem high {d : ℕ} (large : Fintype.card ν < d) (x : R) :
    level ρ d x ↔ x ∈ Ring.jacobson R := by
  rw [← mem_jac,jac_max]
  constructor
  · intro h a b
    have s := identity ρ (right ρ (left ρ h a) b)
    refine ⟨Fintype.card ν,faithful ?_⟩
    rw [map_pow,map_zero,pure_power (all_terms large s)]
  intro h y
  have v := h 1 y
  rw [one_mul] at v
  have t := poly_one (v.map ρ)
  rw [t,sub_self]
  exact dvd_zero _

theorem final_space : stage ρ (Fintype.card ν) = jac R := by
  ext x
  rw [mem_stage,high ρ faithful (Nat.lt_succ_self _),mem_jac]

end QIso.DirectRadical
set_option autoImplicit false
open scoped Classical
namespace QIso.DirectRadical
open Polynomial Multiplicity
universe u w
variable {R : Type u} [Ring R] {ν : Type w} [Fintype ν] [DecidableEq ν]
    {p : ℕ} [Fact p.Prime] (ρ : R →+* Matrix ν ν (ZMod p)) [Module (ZMod p) R]

variable [Finite R] (faithful : Function.Injective ρ)
include faithful

theorem scan_eq (Y : Set R) (spans : Submodule.span (ZMod p) Y = ⊤) {h : ℕ}
    (bound : Fintype.card ν ≤ h) (x : R) :
    x ∈ scan p ρ Y (Nat.log p h + 1) ↔ x ∈ Ring.jacobson R := by
  rw [checked ρ Y spans,mem]
  exact high ρ faithful (bound.trans_lt (Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt h)) x

theorem restricted_eq (x : R) :
    x ∈ survivors ρ (Nat.log p (Fintype.card ν) + 1) ↔ x ∈ Ring.jacobson R :=
  high ρ faithful (Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt _) x

end QIso.DirectRadical
