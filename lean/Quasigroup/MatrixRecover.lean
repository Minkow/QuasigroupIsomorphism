import Quasigroup.MatrixSection
import Quasigroup.AffineTable

/-! Use the same table for all generator lifts. The length allowance for
the fiber and for the projected subgroup combine additively in log order. -/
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

variable {Y : Type v} [AddCommGroup Y] [DistribMulAction C Y] [DistribMulAction G Y]
  {π : G →* C} (eq : ∀ (g : G) (y : Y), g • y = π g • y) (P : Patch G Y)

namespace Projection
variable {x : Input G} (s : Projection x π)

def representative (c : π.range) := s.table.back c.val

theorem right : Function.RightInverse s.representative π.rangeRestrict :=
  fun c => Subtype.ext (s.lift c)

theorem value (c : π.range) : letI := (projectedPatch eq P).act
    (projectedPatch eq P).descend.error c =
      (QuotientAddGroup.mk' (transSpace eq P)) (P.error (s.representative c)) :=
  (fixes eq).from_source P _ s.right _

variable (p : ℕ) [Fact p.Prime] [Module (ZMod p) Y] [FiniteDimensional (ZMod p) Y]
    {w : Y} (a : (projectedPatch eq P).Output w)

def restore : P.Solution w :=
  (fixes eq).byTable P s.representative s.right
    ((fixes eq).linearSection P p s.fiber.gens s.fiber.all)
    ((fixes eq).kernelGenerators P p s.fiber.gens s.fiber.all s.fiber.member s.fiber.test) a

variable [Finite G]

theorem restore_bound :
    (s.restore eq P p a).val.number ≤ a.val.number + Nat.log2 (Nat.card π.rangeRestrict.ker) := by
  unfold restore
  apply ((fixes eq).byTable_size P _ _ _ _ _).trans
  apply Nat.add_le_add_left
  rw [Patch.Quiet.kernelGenerators,Patch.zero_size]
  exact Patch.program_size _ _ _ _ _ _

theorem log_bound (π : G →* C) :
    Nat.log2 (Nat.card π.range) + Nat.log2 (Nat.card π.rangeRestrict.ker) ≤
      Nat.log2 (Nat.card G) := by
  letI : Finite π.range := Finite.of_surjective _ π.rangeRestrict_surjective
  have prod : Nat.card π.range * Nat.card π.rangeRestrict.ker = Nat.card G := by
    rw [MonoidHom.ker_rangeRestrict,← Subgroup.index_ker π,Subgroup.index_mul_card]
  apply (Nat.le_log2 Nat.card_pos.ne').mpr
  rw [pow_add,←prod]
  exact Nat.mul_le_mul ((Nat.le_log2 Nat.card_pos.ne').mp le_rfl)
    ((Nat.le_log2 Nat.card_pos.ne').mp le_rfl)

theorem restore_size {d : ℕ} (cap : a.val.number ≤ Nat.log2 (Nat.card π.range) + d) :
    (s.restore eq P p a).val.number ≤ Nat.log2 (Nat.card G) + d := by
  have e := s.restore_bound eq P p a
  have h := log_bound π
  omega

end Projection

end QIso.Mixed
