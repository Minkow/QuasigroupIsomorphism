import Quasigroup.CenterBudget
import Quasigroup.IntrinsicPresentation
import Quasigroup.IdempotentOrbit

/-! The algebra scan with counts in terms of the input dimension.
The two costs count coefficient queries and idempotent products. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DirectRadical
open CentralSplit Module
universe u v w
variable (R : Type u) [Ring R] [Finite R] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) R] [FiniteDimensional (ZMod p) R]

abbrev Abar := R ⧸ computedIdeal R p

instance finiteAbar : Finite (Abar R p) :=
  Finite.of_surjective (Ideal.Quotient.mk (computedIdeal R p)) Ideal.Quotient.mk_surjective

omit [Finite R] in
theorem quotient_dimension : finrank (ZMod p) (Abar R p) ≤ rank p R := by
  let f := (Ideal.Quotient.mkₐ (ZMod p) (computedIdeal R p)).toLinearMap
  have onto : Function.Surjective f := Ideal.Quotient.mk_surjective
  have t := f.finrank_range_le
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at t
  exact t

abbrev centerTests := tests (ZMod p) (C (ZMod p) (Abar R p))

theorem scan_bounds :
    (centerTests R p).length = (scan R p).count ∧
    (scan R p).count ≤ rank p R ∧
    attempts (ZMod p) (centerTests R p) ≤ (rank p R)^2 * p := by
  have h : Nonempty (Shape (Abar R p)) := by
    obtain ⟨D⟩ := shaped R
    exact ⟨⟨D.n,D.K,D.fields,D.d,D.pos,(Ideal.quotEquivOfEq (computed_eq R p)).trans D.E⟩⟩
  obtain ⟨D⟩ := h
  have e : (scan R p).count = D.n :=
    (Fintype.card_congr (D.matchPart (ZMod p))).trans (Fintype.card_fin _)
  rw [e]
  refine ⟨D.length_eq _,(D.components_bound _).trans (quotient_dimension R p),?_⟩
  refine (D.full (ZMod p)).trans ?_
  rw [Nat.card_eq_fintype_card,ZMod.card]
  exact Nat.mul_le_mul_right p (Nat.pow_le_pow_left (quotient_dimension R p) 2)

variable {F : Type v} [Field F] {T : Type w} [AddCommGroup T]
  [Module F T] [Finite T] (act : R →+* End F T) (faithful : Function.Injective act)

include faithful in
theorem linear_scan :
    let D := scan R p
    Function.Surjective D.π ∧ (∀ x, D.π x = 0 ↔ x ∈ result p R) ∧
    D.count ≤ rank p R ∧
    (∀ i, Nat.card (D.K i) ^ D.size i ≤ Nat.card T) ∧
    count (regular p R) (Nat.log p (rank p R)+1) + attempts (ZMod p) (centerTests R p) ≤
      (Nat.log p (rank p R)+1+p) * (rank p R)^2 := by
  obtain ⟨h,f,b⟩ := scanned R p
  obtain ⟨_,s,t⟩ := scan_bounds R p
  refine ⟨h,f,s,fun i => column_size act faithful _ ((scan R p).covers i),?_⟩
  rw [add_mul, mul_comm p]
  exact Nat.add_le_add b t

end QIso.DirectRadical
