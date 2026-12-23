import Quasigroup.CharNil
import Quasigroup.TraceScan
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-! If a component vanishes everywhere, a faithful action makes
the element nilpotent by Cayley--Hamilton. Only the diagonal-block
characteristic polynomials are used here. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Multiplicity
open Polynomial Finset
universe u v w t
variable {p : ℕ} [Fact p.Prime]
    {R : Type u} [Ring R] {ν : Type v} [Fintype ν] [DecidableEq ν]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    {K : ι → Type t} [∀ j, Field (K j)] [∀ j, Algebra (ZMod p) (K j)]
    {m : ι → ℕ} {n : ℕ}

namespace Diagram
variable (D : Diagram p R ν K m n)

def radical := TwoSidedIdeal.ker D.π

theorem mem (x : R) : x ∈ D.radical ↔ D.π x = 0 := TwoSidedIdeal.mem_ker _

theorem nilpotent (faithful : Function.Injective D.act) {x : R} (hx : x ∈ D.radical) :
    IsNilpotent x := by
  refine ⟨Fintype.card ν,faithful ?_⟩
  rw [map_pow,map_zero]
  apply pure_power
  rw [grouped D.typ (D.triangular x) (fun j => factor (D.b j) (D.π x j)) (D.simple x)]
  apply prod_eq_one
  intro j _
  rw [(D.mem _).mp hx,Pi.zero_apply,factor_zero,one_pow]

end Diagram
end QIso.Multiplicity
