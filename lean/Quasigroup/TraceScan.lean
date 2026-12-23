import Quasigroup.ProbeList
import Quasigroup.TraceKernel
import Mathlib.Algebra.Module.ZMod

/-! The right-hand tests may use the same fixed additive generating
set in every pass. The scan is expressed using only the input action,
the product, and the characteristic. -/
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

theorem minus (i : ℕ) {x z : R} (hx : x ∈ D.stage i) (hz : z ∈ D.stage i) :
    x-z ∈ D.stage i := by
  intro j m
  rw [map_sub,Pi.sub_apply,hx j m,hz j m,sub_self]

theorem linear_left (i : ℕ) {x z : R} (hx : x ∈ D.stage i) (hz : z ∈ D.stage i) (y : R) :
    D.test i (x-z) y = D.test i x y - D.test i z y := by
  rw [D.formula _ _ (D.minus i hx hz),D.formula i x hx,D.formula i z hz,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [map_sub,Pi.sub_apply,sub_mul,Matrix.trace_sub,map_sub,neg_sub',mul_sub]

theorem linear_right (i : ℕ) {x : R} (hx : x ∈ D.stage i) (y z : R) :
    D.test i x (y-z) = D.test i x y - D.test i x z := by
  rw [D.formula _ x hx,D.formula i x hx,D.formula i x hx,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [map_sub,Pi.sub_apply,mul_sub,Matrix.trace_sub,map_sub,neg_sub',mul_sub]

def quiet (i : ℕ) (x : R) (hx : x ∈ D.stage i) : AddSubgroup R :=
  AddSubgroup.ofSub {y | D.test i x y = 0}
    ⟨0,by
      simpa only [sub_self] using D.linear_right i hx 0 0⟩
    (by
      intro a ha b hb
      simp only [Set.mem_setOf_eq] at ha hb ⊢
      rw [← sub_eq_add_neg,D.linear_right i hx,ha,hb,sub_zero])

variable [Module (ZMod p) R] (Y : Set R) (spans : Submodule.span (ZMod p) Y = ⊤)
include spans

theorem checked (i : ℕ) : scan p D.act Y i = D.stage i := by
  induction i with
  | zero => exact D.start.symm
  | succ i ih =>
    rw [scan,ih]
    ext x
    constructor
    · rintro ⟨hx,h⟩
      have le : Submodule.span (ZMod p) Y ≤ (D.quiet i x hx).toZModSubmodule p :=
        Submodule.span_le.mpr h
      rw [spans] at le
      exact (D.kernel i x).mpr ⟨hx,fun y _ => le (Submodule.mem_top (x := y))⟩
    exact fun h => ⟨D.downward i h,fun y _ => D.invisible i x h y⟩

theorem computes {h : ℕ} (bound : n ≤ h) :
    scan p D.act Y (Nat.log p h + 1) = {x | D.π x = 0} := by
  rw [D.checked Y spans]
  exact D.last (bound.trans_lt (Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt h))

end Diagram
end QIso.Multiplicity
