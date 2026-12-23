import Quasigroup.PrimeCutsAtlas
import Quasigroup.PrimeCutsDepth

/-! A first derived step maps the actual kernel into the common inverse image of the prime cores. Its derived length beyond the original kernel is at most one plus the common logarithmic dimension bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
variable {I : Type u} [Fintype I] (D : I → Input G)
variable (B : ∀ i, (D i).Answer l)

open Separation
abbrev actual := (map D B).ker.map (joint (board D B)).subtype

omit [Fintype I] in
theorem from_start [Finite G] : start D ≤ actual D B :=
  (contains D).trans (flat_gap D B).lower

omit [Fintype I] in
theorem after_one [Finite G] : derived (actual D B) 1 ≤ kernel D := (flat_gap D B).upper

omit [Fintype I] in
theorem extra_step [Finite G] {r : ℕ} (m : ∀ i, (D i).d ≤ 2^r) :
    derived (actual D B) (1+r) ≤ start D := by
  rw [join]
  exact (derived_mono (after_one D B) r).trans (derived_bound D m)

omit [Fintype I] in
theorem actual_depth [Finite G] {r s : ℕ} (m : ∀ i, (D i).d ≤ 2^r)
    (old : derived (start D) s = ⊥) : derived (actual D B) (1+r+s) = ⊥ := by
  rw [join]
  exact bot_unique ((derived_mono (extra_step D B m) s).trans old.le)

end QIso.PrimeCuts

