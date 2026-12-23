import Quasigroup.InnerLayerCoordinates
import Quasigroup.CoverEndpoint

/-! Minimal pullback data for simultaneous tests. There is no assumption on multiplier orders or on central closedness of a form group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SliceLift
open Separation Subgroup InnerLayer
universe u
variable {G : Type u} [Group G] {ι : Type u} {W C : ι → Type u}
    [∀ i, Group (C i)] [∀ i, Group (W i)] {π : G →* ∀ i, C i} {z : ∀ i, W i →* C i}
    {pn : ι → ℕ} {a b p : ℕ}
set_option maxHeartbeats 960000
open Separation.Cover

structure Atlas (π : G →* ∀ i, C i) (z : ∀ i, W i →* C i) (pn : ι → ℕ) (a b : ℕ) : Prop where
  full : Function.Surjective π
  covers : ∀ i, Function.Surjective (z i)
  perfect : ∀ i, Perfect (⊤ : Subgroup (W i))
  primes : ∀ i, (pn i).Prime
  factors : ∀ i, Nonempty (InnerLayer.Test (W i) (pn i) a b)
  pg : ∀ i, IsPGroup (pn i) (localMap π z i).ker

theorem Atlas.radical (d : Atlas π z pn a b) (i : ι) :
    IsPGroup (pn i) (Cover.radical π z i) :=
  return_prime π z d.full d.perfect i (d.pg i)

variable [Finite G] [Fintype ι] [∀ i, Finite (W i)] [IsSolvable π.ker]

attribute [local instance] Cover.Factor.field Cover.Factor.char

theorem of_cover {A : Finset ℕ} (d : Data π z A pn a b) : Atlas π z pn a b := by
  refine ⟨d.full,d.covers,d.perfect,fun i => (d.primes i).2,?_,?_⟩
  · intro i
    let D := Classical.choice (d.factors i)
    exact ⟨⟨D.K,D.m,D.large,D.threshold,D.ratio,D.f,D.sites⟩⟩
  intro i
  let R := Classical.choice (d.factors i)
  haveI := local_soluble π z d.full d.perfect i
  exact (R.give (d.primes i).2 (local_perfect π z i) (localMap π z i)
    (local_sur π z d.full d.perfect i) ((local_size π z d.full d.perfect i).trans d.mass)).1

end QIso.SliceLift

