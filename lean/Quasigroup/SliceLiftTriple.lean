import Quasigroup.SliceLiftTogether
import Quasigroup.SliceLiftOrder

/-! Three elementary letters, transported into the prescribed normal slices and annihilating every small module in the defining characteristic. -/
noncomputable section
set_option autoImplicit false
namespace QIso.SliceLift
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {ι : Type u} {W : ι → Type u} [∀ i, Group (W i)]
    {π : G →* ∀ i, W i} {P : ι → Subgroup G} (c : Slices π P)
    {s : Finset ι} {p q : ℕ} (pg : ∀ i ∈ s, IsPGroup p (P i ⊓ π.ker : Subgroup G))
set_option maxHeartbeats 760000

open Cross Planes Planes.PlanarSL
variable {K : Type v} [Field K] {D : Type w} [Fintype D] [DecidableEq D]
    {a j k : D}
variable [Finite G] [Fact p.Prime] [CharP K p] {Y : Type u} [Group Y] (f : G →* Y)
    {b : ℕ} (F : (Fin 3 → SL K D) →* ∀ i, W i) (within : ∀ x, ∀ j ∉ s, F x j = 1)
    (idx : Fin 3 → ι) (hi : ∀ i, idx i ∈ s)
    (support : ∀ i l, idx i ≠ l → F (letters K p a i) l = 1)

include c pg within hi support
theorem triple (x : a ≠ j) (y : k ≠ a) (z : k ≠ j) (space : 2*b < Fintype.card D ^ 3) :
    ∃ t : Fin 3 → G, (∀ i, t i ∈ P (idx i)) ∧
      (∀ i, π (t i) = F (letters K p a i)) ∧
      (∀ i j, Commute (t i) (t j)) ∧ (∀ i, (t i)^(period p) = 1) ∧
      Screen.{u,u} (f ∘ t) p b := by
  obtain ⟨h,mem⟩ := simultaneous c pg F within (letters K p a) idx hi support
    commute prime_to power
  let B := (s.sup P).subtype
  refine ⟨B ∘ h.t,mem,fun i => congrArg Subtype.val (h.change i),
    fun i j => (h.commute i j).map B,fun i => ?_,?_⟩
  · rw [Function.comp_apply,←map_pow,h.per,map_one]
  exact Screen.same (f.comp B) (view π P s).rangeRestrict
    (view π P s).rangeRestrict_surjective (kernel c pg) (through c F within)
    x y z space h.t h.commute prime_to.symm h.per h.change (fun _ => rfl)

end QIso.SliceLift

