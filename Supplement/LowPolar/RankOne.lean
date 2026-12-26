import Supplement.LowPolar.Fixed
import Supplement.LowPolar.Six

/-!
# The intrinsic order test from two distinct partners

Over the fixed field a cyclic diagonal loses at most a factor
two on passage to the derived group and another factor two
on passage to the central quotient.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LowPolar
open Module Submodule Polar Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V]
open Subgroup Overlap
variable {O : Model K V} {n : ℕ}
  {T : Type v} [Group T]

open Hyperbolic Recognition

omit [Finite V] in
theorem torus [Finite T] (P Q : Pair O) (u : P.u = Q.u) (v : P.v ≠ Q.v)
    (e : T ≃* Projectivization (fullGroup O)) :
    ∃ t : T, Nat.card (fixedUnits O.s) ≤ 4 * orderOf t := by
  obtain ⟨a,b⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := fixedUnits O.s)
  let g : Recognition.Derived O := ⟨_,derived P a.val ((divU_iff _ _).mp a.property)⟩
  let π := QuotientGroup.mk' (center (Recognition.Derived O))
  let t := e.symm (π g)
  let m := orderOf t
  have h : g^m ∈ center (Recognition.Derived O) := by
    apply (QuotientGroup.eq_one_iff _).mp
    apply e.symm.injective
    change e.symm (π (g^m)) = e.symm 1
    rw [map_pow,map_pow,map_one]
    exact pow_orderOf_eq_one t
  let c := a^m
  have r := (divU_iff _ _).mp c.property
  let y : Recognition.Derived O := ⟨_,derived Q c.val r⟩
  have z : (g^m).val = axis P (c.val^2) := by
    rw [Subgroup.coe_pow]
    change (axis P (a.val^2))^m = axis P ((a^m).val^2)
    rw [←map_pow,←pow_mul,Subgroup.coe_pow,←pow_mul,Nat.mul_comm]
  have w : axis P (c.val^2) * axis Q (c.val^2) = axis Q (c.val^2) * axis P (c.val^2) := by
    rw [←z]
    exact congrArg Subtype.val (mem_center_iff.mp h y).symm
  have f : c^2 = (c^2)⁻¹ := Subtype.ext (Units.ext
    (distinct P Q u v ((divU_iff _ _).mp (c^2).property) w))
  have s : a^(4*m) = 1 := by
    rw [Nat.mul_comm,pow_mul]
    change c^4 = 1
    rw [show 4 = 2+2 from rfl,pow_add]
    exact eq_inv_iff_mul_eq_one.mp f
  exact ⟨t,b.ge.trans (orderOf_le_of_pow_eq_one (Nat.mul_pos (by decide) (orderOf_pos _)) s)⟩

theorem rank_one [Finite T] [IsSimpleGroup T] (P Q : Pair O) (u : P.u = Q.u)
    (v : P.v ≠ Q.v) (e : T ≃* Projectivization (fullGroup O))
    (d : finrank K V ≤ 4) (r : finrank K V ≤ 3 ∨ ∀ x, O.s.σ x = x) : Threshold.Square T := by
  obtain ⟨t,z⟩ := torus P Q u v e
  have l : orderOf t ≤ Threshold.height t := le_trans (le_max_right _ _) (le_max_right _ _)
  have a : 2^40 ≤ Threshold.height t := le_max_left _ _
  have k : Nat.card (fixedUnits O.s)+1 ≤ 5*Threshold.height t := by omega
  have b : Nat.card T ≤ (5*Threshold.height t)^12 := by
    rcases r with p|p
    · have y := triangular (d := 6) e ((Nat.mul_le_mul p (Nat.succ_le_succ p)).trans (by decide))
      rw [show 12 = 2*6 from rfl,pow_mul]
      exact y.trans (Nat.pow_le_pow_left ((field_square O.s).trans (Nat.pow_le_pow_left k _)) _)
    have y := triangular (d := 12) e ((Nat.mul_le_mul d (Nat.succ_le_succ d)).trans (by decide))
    exact y.trans (Nat.pow_le_pow_left ((field_size O.s p).trans k) _)
  refine ⟨t,b.trans ?_⟩
  rw [mul_pow,show 20 = 8+12 from rfl,pow_add]
  exact Nat.mul_le_mul_right _ (le_trans (by decide : 5^12 ≤ 2^40)
    (a.trans (Nat.le_self_pow (by decide) _)))

end QIso.Supplement.LowPolar
