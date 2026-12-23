import Quasigroup.SliceLiftAxis
import Quasigroup.CrossLifts

/-! Lift a whole commuting family using one complement. The off-axis property is promoted to membership in the requested normal slice for each individual letter. -/
noncomputable section
set_option autoImplicit false
namespace QIso.SliceLift
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {ι : Type u} {W : ι → Type u} [∀ i, Group (W i)]
    {π : G →* ∀ i, W i} {P : ι → Subgroup G} (c : Slices π P)
    {s : Finset ι} {p q : ℕ} (pg : ∀ i ∈ s, IsPGroup p (P i ⊓ π.ker : Subgroup G))
set_option maxHeartbeats 760000

open Cross
variable {R : Type v} [Group R] (F : R →* ∀ i, W i)
  (within : ∀ x, ∀ j ∉ s, F x j = 1)

def through : R →* (view π P s).range :=
  F.codRestrict _ (fun x => image c (within x))

variable [Finite G] [Fact p.Prime] {α : Type w}
    (r : α → R) (idx : α → ι) (hi : ∀ a, idx a ∈ s)
    (support : ∀ a j, idx a ≠ j → F (r a) j = 1)
    (comm : ∀ i j, Commute (r i) (r j))
    (cop : p.Coprime q) (per : ∀ i, r i ^ q = 1)
include c pg hi support comm cop per
theorem simultaneous :
    ∃ z : Lift (view π P s).rangeRestrict ((through c F within) ∘ r) q,
      ∀ i, (z.t i).val ∈ P (idx i) := by
  let B := through c F within
  have m (i j) : Commute ((B ∘ r) i) ((B ∘ r) j) := (comm i j).map B
  have e (i) : ((B ∘ r) i)^q = 1 := by rw [Function.comp_apply,←map_pow,per,map_one]
  haveI : Finite (view π P s).range := Finite.of_surjective _ (view π P s).rangeRestrict_surjective
  obtain ⟨t⟩ := lift_family _ (view π P s).rangeRestrict_surjective (kernel c pg) m cop e
  refine ⟨t,fun i => axis c pg (hi i) (t.t i) ?_ (t.per i) cop⟩
  have a : π (t.t i).val = F (r i) := congrArg Subtype.val (t.change i)
  rw [a]
  exact support i

end QIso.SliceLift

