import Supplement.LowPolar.Vectors
import Supplement.LowPolar.Shell

/-!
# Improving the triangular order bound in dimension six

Two successive choices of a vector with nonzero norm save
one field factor each, up to an absolute constant.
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

theorem step_order (U : Submodule K V) {v : V} (p : v ∈ perp O.B U)
    (z : O.N v ≠ 0) (h : ∀ a, O.s.σ a = a) {m : ℕ} (d : finrank K (perp O.B U) ≤ m+1) :
    Nat.card (fixed O U) ≤ 4 * Nat.card K^m * Nat.card (fixed O (U ⊔ K ∙ v)) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := K))
  have u := save U p z h
  rw [Module.natCard_eq_pow_finrank (K := K) (V := perp O.B U)] at u
  refine u.trans ?_
  calc
    _ ≤ 4 * Nat.card K^(m+1) * Nat.card (fixed O (U ⊔ K ∙ v)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.card_pos d))
    _ = _ := by ring

theorem two_savings (m : finrank K V = 6) (h : ∀ a, O.s.σ a = a)
    (u : ∃ x, O.N x ≠ 0) (e : T ≃* Projectivization (fullGroup O)) :
    Nat.card T ≤ 16 * Nat.card K ^ 19 := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI := Implementer.finiteLinear K V
  obtain ⟨C⟩ := PolarIndex.chart O 2 (by omega)
  obtain ⟨v,w,a,b,c,d⟩ := directions C u
  have nz : v ≠ 0 := by
    intro y
    have t := O.homogeneous 0 v
    apply a
    rwa [zero_smul,←y,mul_zero,zero_mul] at t
  have one := finrank_span_singleton (K := K) nz
  let W := (K ∙ v) ⊔ (K ∙ w)
  have s : (K ∙ v) < W := lt_iff_le_not_ge.mpr ⟨le_sup_left,fun t =>
    c (t (Submodule.mem_sup_right (mem_span_singleton_self w)))⟩
  have r := Submodule.finrank_lt_finrank_of_lt s
  have f : Nat.card T ≤ Nat.card (fullGroup O) := by
    rw [Nat.card_congr e.toEquiv]
    exact (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective
      (center (Recognition.Derived O)))).trans (Subgroup.card_le_of_le (Recognition.inside O))
  have l := step_order (⊥ : Submodule K V)
    (show v ∈ perp O.B ⊥ from fun x t => by rw [show x = 0 from t,O.B.zero_right]) a h
    (by have := codimension O.B ⊥; omega : finrank K (perp O.B ⊥) ≤ 5+1)
  rw [bottom,bot_sup_eq] at l
  have k : w ∈ perp O.B (K ∙ v) := by
    intro x t
    obtain ⟨y,rfl⟩ := mem_span_singleton.mp t
    rw [O.B.scale,d,mul_zero]
  have j := step_order _ k b h
    (by have := codimension O.B (K ∙ v); omega : finrank K (perp O.B (K ∙ v)) ≤ 4+1)
  have z : Nat.card (fixed O W) ≤ Nat.card K^10 := by
    have q : finrank K (perp O.B W) ≤ 4 := by have := codimension O.B W; omega
    have g := (Index.triangular O.B W).trans (Nat.pow_le_pow_right Nat.card_pos
      (Nat.mul_le_mul q (Nat.succ_le_succ q)))
    apply (Subgroup.card_le_of_le (show fixed O W ≤ Index.fixes O.B W from inf_le_right)).trans
    apply le_of_not_gt
    intro x
    have y := Nat.pow_lt_pow_left x (by decide : 2 ≠ 0)
    rw [←pow_mul] at y
    exact y.not_ge g
  refine (f.trans l).trans ((Nat.mul_le_mul_left _ (j.trans (Nat.mul_le_mul_left _ z))).trans ?_)
  exact le_of_eq (by ring)

end QIso.Supplement.LowPolar
