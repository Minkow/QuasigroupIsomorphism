import Quasigroup.CentralPiece
import Mathlib.GroupTheory.Nilpotent

/-! Bridge the ambiently indexed filtration to the standard class,
including the trivial group. Record the exact order of each quotient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Weighted
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {x y z : G}

variable {H : Subgroup G} [H.Normal] {i j k n s : ℕ}

omit [H.Normal] in
theorem ambient (H : Subgroup G) (n : ℕ) :
    (lowerCentralSeries H n).map H.subtype = level H (n+1) := by
  induction n with
  | zero =>
    rw [lowerCentralSeries_zero,←MonoidHom.range_eq_map,range_subtype]
    rfl
  | succ n ih =>
    change (⁅lowerCentralSeries H n,⊤⁆ : Subgroup H).map H.subtype = ⁅level H (n+1),H⁆
    rw [map_commutator,ih,←MonoidHom.range_eq_map,range_subtype]

omit [H.Normal] in
theorem class_iff [Group.IsNilpotent H] :
    ClassLE H n ↔ Group.nilpotencyClass H ≤ n := by
  rw [ClassLE,←ambient,Subgroup.map_eq_bot_iff_of_injective _ H.subtype_injective,
    lowerCentralSeries_eq_bot_iff_nilpotencyClass_le]

omit [H.Normal] in
theorem stuck (eq : level H (i+1) = level H (i+2)) (j : ℕ) :
    level H (i+j+1) = level H (i+1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change ⁅level H (i+j+1),H⁆ = _
    rw [ih]
    exact eq.symm

theorem separated [Group.IsNilpotent H] (lt : i < Group.nilpotencyClass H) :
    level H (i+1) ≠ level H (i+2) := by
  intro same
  apply lt.not_ge
  rw [←class_iff,ClassLE,←stuck same (Group.nilpotencyClass H)]
  exact (class_iff.mpr le_rfl : ClassLE H (Group.nilpotencyClass H)).kills (by omega)

theorem order (H : Subgroup G) [H.Normal] (n : ℕ) :
    Nat.card (level H n) = Nat.card (piece H n) * Nat.card (level H (n+1)) := by
  have k := card_eq_card_quotient_mul_card_subgroup (den H n)
  have e := Nat.card_congr (subgroupOfEquivOfLe (decrease H (Nat.le_succ n))).toEquiv
  exact k.trans (congrArg (Nat.card (piece H n) * ·) e)

theorem trivial_size (h : level H n = ⊥) : Nat.card (piece H n) = 1 := by
  have e := order H n
  rw [h,bot_unique ((decrease H (Nat.le_succ n)).trans_eq h),card_bot,mul_one] at e
  exact e.symm

end QIso.Weighted
