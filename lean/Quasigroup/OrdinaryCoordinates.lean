import Quasigroup.OrdinaryOrient
import Quasigroup.OrdinaryForm

/-! The two kinds of coordinates allowed at a large factor. In linear
type perfection follows from elementary generation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Ordinary
open Gluing Gluing.Patch BlockTest Tensor Separation
attribute [local instance] contra Tensor.diagonal
universe u v w t r i
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
    {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]

open Matrix Standard
attribute [local instance] naturalAction
variable {K : Type t} [Field K] {N : Type r} [DecidableEq N] [Fintype N]
    (large : 9 ≤ Fintype.card N)

open Parabolic

inductive Coordinates (K N G : Type*) [Field K] [Fintype N] [DecidableEq N] [Group G] where
  | linear (σ : SpecialLinearGroup N K ≃* G)
  | split (s : Parabolic.Shape K) [act : DistribMulAction G (V N K)]
      (B : Frame (I := N) s G) (q : Frame.Quadratic (I := N) s G)
      (perf : Perfect (⊤ : Subgroup G))

include large in
theorem perfect_sl (K : Type t) [Field K] : Perfect (⊤ : Subgroup (SpecialLinearGroup N K)) := by
  apply generated
  intro i j ij a
  obtain ⟨k,ki,kj,_⟩ := Coefficient.pick4 (by omega) i j i j
  rw [← mul_one a,← across ij ki.symm kj]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

namespace Coordinates
variable (D : Coordinates K N G)

def allows (p : ℕ) (X : Type*) [AddCommGroup X] [DistribMulAction G X] : Prop :=
  by
  cases D with
  | linear σ => exact Slot p σ X
  | split _ _ _ _ => exact Frame.Copy p G N K X

include large

include D in
theorem perfect : Perfect (⊤ : Subgroup G) := by
  cases D with
  | linear σ =>
    have e := (perfect_sl large K).image σ.toMonoidHom
    rwa [Subgroup.map_top_of_surjective _ σ.surjective] at e
  | split _ _ _ perf => exact perf

variable [Finite K] [CharP K p] [Finite G]

theorem single (h : D.allows p X) : Active G X := by
  letI := primeSpace p K K
  cases D with
  | linear σ => exact Slot.single (σ := σ) (p := p) large h
  | split s B q perf => exact B.active_copy (p := p) q (fun _ _ => perf) large h

theorem tensor [Module (ZMod p) X] [Module (ZMod p) Y] (h : D.allows p X)
    (k : D.allows p Y) : HOneZero G (X ⊗[ZMod p] Y) := by
  letI := primeSpace p K K
  cases D with
  | linear σ => exact Slot.tensor (σ := σ) (p := p) large h k
  | split s B q perf => exact B.tensor (p := p) q (fun _ _ => perf) large h k

end Coordinates

end QIso.Ordinary
