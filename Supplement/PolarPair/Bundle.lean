import Supplement.PolarPair.Residual

/-!
# Reading successive translation parameters

A translation changes a vector by a known multiple of its
parameter modulo the pivot. After that parameter is available
the same translation can be removed from later tests.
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

variable {U : Submodule K V}

theorem Slide.offset (a : Slide O x w t g) (p : x ∈ U) (v : V) :
    g v - v - O.B x v • w ∈ U := by
  rw [a,step,show v + (O.B x v • w + (twist O * O.B w v) • x) + (t * O.B x v) • x -
    v - O.B x v • w = (twist O * O.B w v) • x + (t * O.B x v) • x by abel]
  exact U.add_mem (U.smul_mem _ p) (U.smul_mem _ p)

theorem Slide.stable (a : Slide O x w t g) (p : x ∈ U) (k : w ∈ U) (v : V) :
    g v ∈ U ↔ v ∈ U := by
  have l := U.add_mem (a.offset p v) (U.smul_mem (O.B x v) k)
  rw [sub_add_cancel] at l
  have e : v + (g v - v) ∈ U ↔ v ∈ U := U.add_mem_iff_left l
  rwa [add_comm,sub_add_cancel] at e

theorem read_extra (a : Slide O x w t g) (p : x ∈ U)
    {v : V} (n : O.B x v ≠ 0) (m : v ∈ U) (r : g v ∈ U) : w ∈ U := by
  have k := U.sub_mem (U.sub_mem r m) (a.offset p v)
  rw [sub_sub_cancel] at k
  simpa only [inv_smul_smul₀ n] using U.smul_mem (O.B x v)⁻¹ k

end QIso.Supplement.PolarPair
