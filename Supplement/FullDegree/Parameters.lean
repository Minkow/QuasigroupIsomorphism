import Supplement.FullDegree.Translations
import Supplement.PolarPair.Growth

/-!
# Surjectivity of the translation parameter

Singular vectors span the complementary space. A short root for
each singular summand belongs to the derived group, even when
the field has order two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FullDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}

variable (P : Pair O)
local notation "R" => P.part.rest

variable [Finite K] [Finite V] (hi : 11 ≤ finrank K V)
include hi

omit [Finite K] in
theorem rest_dim : 9 ≤ finrank K P.part.rest := by
  rw [P.rank] at hi
  omega

theorem exists_param (z : R) : ∃ g : group P, Param P g.val z := by
  let U := growth (Derived O) (singular_u P)
  have mem (w : R) (s : Singular P.residual w) : w.val ∈ U := by
    have root : Roots (Derived O) O P.u w.val := by
      intro c
      obtain ⟨g,h⟩ := derived_root (by omega) (singular_u P) ((show Singular O w.val from s).scale c)
        (by rw [O.B.scale,left P,mul_zero])
      exact ⟨g.val,g.property,h⟩
    exact root.grows _ (left P w)
  obtain ⟨Q,l,k⟩ := spare P.residual (K ∙ z) (by
    have := rest_dim P hi
    have := size_line K z
    omega)
  obtain ⟨c,e,f⟩ := correct_norm P.residual Q z (l _ (mem_span_singleton_self z))
    (k _ (mem_span_singleton_self z)) 0
  have m : z.val ∈ U := by
    have t := mem (z+(Q.v+c•Q.u))
      ⟨e.trans (origin _).1,f.trans (origin _).2⟩
    have r := U.add_mem (mem Q.v ⟨Q.vv,Q.qv⟩) (U.smul_mem c (mem Q.u ⟨Q.uu,Q.qu⟩))
    exact (U.add_mem_iff_left r).mp t
  obtain ⟨g,h,t,k⟩ := available m
  exact ⟨⟨⟨g,h⟩,z,t,k⟩,t,k⟩

end QIso.Supplement.FullDegree
