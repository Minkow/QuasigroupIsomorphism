import Quasigroup.MatrixSeries

/-! At the outer boundary of the matrix routine the two logarithmic
allowances add up to at most the one allowance of the source. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Mixed
open Short Schreier Glue Gluing Tensor Soluble.Linear
universe u v w r t
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {C : Type w} [Group C] {D : Type r} [Group D]
    [DistribMulAction C M] [DistribMulAction D M]
    {p a b N : ℕ}

namespace Series

variable {n : ℕ} [pr : Fact p.Prime] (L : Series C M n) (k : ∀ x : M, p • x = 0)
    (tables : Tables.{u,w} C) {Y : Type v} [AddCommGroup Y] [Finite Y] [DistribMulAction C Y]
    (R : Section C M Y) [Finite G] [DistribMulAction G Y] (x : Input G) (π : G →* C)
    (eq : ∀ (g : G) (y : Y), g • y = π g • y) (P : Patch G Y) (w : Y)

theorem output :
    (L.matrix k tables Y R G x π eq P w).val.number ≤ Nat.log2 (Nat.card G) := by
  letI : Finite π.range := Finite.of_surjective _ π.rangeRestrict_surjective
  letI modp : Module (ZMod p) Y := AddCommGroup.zmodModule (killed R k)
  letI dimp : FiniteDimensional (ZMod p) Y := Module.Finite.of_finite
  letI := (projectedPatch eq P).act
  let s := tables G x π
  let z := (QuotientAddGroup.mk' (transSpace eq P)) w
  let T := finalSection eq P R
  let a : (projectedPatch eq P).Output w :=
    L.embedded.image π.range s.projected _ T (projectedPatch eq P).descend z
  have cap : a.val.number ≤ Nat.log2 (Nat.card π.range) :=
    L.generators s.projected π.range.subtype_injective T (projectedPatch eq P).descend z
  have h := @Projection.restore_size G _ C _ Y _ _ _ π eq P x s p pr modp dimp w a
    inferInstance 0 cap
  exact h

end Series

end QIso.Mixed
