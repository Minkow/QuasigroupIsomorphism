import Supplement.FullDegree.Translations
import Supplement.PolarPair.Residual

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
  obtain ⟨g,h,t,k⟩ := residual_slide (by omega) (singular_u P) (left P z)
  exact ⟨⟨⟨g,h⟩,z,t,k⟩,t,k⟩

end QIso.Supplement.FullDegree
