import Supplement.PolarPair.Growth

/-!
# Translations with arbitrary perpendicular parameter

Correct the norm in a spare plane orthogonal to the point and
the parameter. All three singular summands give short roots in
the derived group.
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

theorem residual_slide [Finite V] [Finite K] (hi : 7 ≤ finrank K V)
    (s : Singular O x) (e : O.B x w = 0) : HasSlide (Recognition.Derived O) O x w := by
  let U := growth (Recognition.Derived O) s
  have generator (v : V) (b : Singular O v) (l : O.B x v = 0) : v ∈ U := by
    have a : Roots (Recognition.Derived O) O x v := fun c =>
      short_derived hi s (b.scale c) (by rw [O.B.scale,l,mul_zero])
    exact a.grows s l
  obtain ⟨P,l,k⟩ := spare O (plane K x w) (by have := plane_size K x w; omega)
  have m : x ∈ plane K x w := Submodule.mem_sup_left (mem_span_singleton_self _)
  have n : w ∈ plane K x w := Submodule.mem_sup_right (mem_span_singleton_self _)
  have u := O.B.flip_zero (l _ m)
  have v := O.B.flip_zero (k _ m)
  obtain ⟨c,b,q⟩ := correct_norm O P w (l _ n) (k _ n) 0
  have r := generator (w+(P.v+c•P.u)) ⟨b.trans (origin O).1,q.trans (origin O).2⟩
    (by rw [O.B.add,O.B.add,O.B.scale,e,v,u,mul_zero,add_zero,zero_add])
  have t := U.add_mem (generator _ ⟨P.vv,P.qv⟩ v) (U.smul_mem c (generator _ ⟨P.uu,P.qu⟩ u))
  exact available ((U.add_mem_iff_left t).mp r)

end QIso.Supplement.PolarPair
