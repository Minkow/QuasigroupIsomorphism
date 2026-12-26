import Supplement.PolarPair.Filtration
import Supplement.PolarPair.Values

/-!
# A totally isotropic subspace for the packet

Only the pivots are required to lie in the isotropic plane.
The two opposite parameters lie in its perpendicular space.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}
open Trim Hyperbolic
variable {n : ℕ} (C : Chart O n) {i j : Fin n}


theorem Slide.lowers {S : Submodule K V} (r : Slide O x w t g) (a : x ∈ S)
    (b : x ∈ Isometry.perp O.B S) (c : w ∈ Isometry.perp O.B S) : Lowers S (Isometry.perp O.B S) g := by
  refine ⟨fun v m => r.fixes (b v m) (c v m),fun v m => ?_,fun v => ?_⟩
  · rw [r,step,O.B.flip_zero (m x a),mul_zero,zero_smul,zero_smul,zero_add,add_zero,add_sub_cancel_left]
    exact S.smul_mem _ a
  rw [r,step,add_assoc v,add_sub_cancel_left]
  let P := Isometry.perp O.B S
  exact P.add_mem (P.add_mem (P.smul_mem _ c) (P.smul_mem _ b)) (P.smul_mem _ b)

def band (m : 4 ≤ n) := plane K (F C (site m 2)) (E C (site m 3))

theorem band_F (m : 4 ≤ n) : F C (site m 2) ∈ band C m :=
  Submodule.mem_sup_left (mem_span_singleton_self _)

theorem band_E (m : 4 ≤ n) : E C (site m 3) ∈ band C m :=
  Submodule.mem_sup_right (mem_span_singleton_self _)

end QIso.Supplement.PolarPair
