import Quasigroup.AffineSplit
import Quasigroup.CombineShifts

/-! Realize the shift equation as a cocycle in the actual quotient
of compatible vectors by the translation image. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
universe u v w r s t l
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {I : Type w} {R : Type r} [AddCommGroup R] {Z : Type s}

namespace Action
variable (P : Action G I A R)

open Gluing
abbrev Space := ↥(compatible P.L)

def linearAction : DistribMulAction G P.Space where
  smul g v := ⟨P.linear g v.val,P.linear_compatible g v.property⟩
  smul_zero _ := Subtype.ext rfl
  smul_add _ _ _ := Subtype.ext rfl
  one_smul v := Subtype.ext (funext fun i => by
    change v.val (P.perm (1:G)⁻¹ i) = v.val i
    rw [inv_one,map_one,Equiv.Perm.one_apply])
  mul_smul g h v := Subtype.ext (funext fun i => by
    change v.val (P.perm (g*h)⁻¹ i) = v.val (P.perm h⁻¹ (P.perm g⁻¹ i))
    rw [mul_inv_rev,map_mul,Equiv.Perm.mul_apply])

def translations := (imageRows P.L).range.comap (compatible P.L).subtype

theorem translation_stable : letI := P.linearAction; InvariantUnder G P.translations := by
  letI := P.linearAction
  exact fun g v h => P.linear_image g (v := v.val) h

variable (b c : I → R) (lands : ∀ g, P.error b g ∈ compatible P.L)
  (target : c-b ∈ compatible P.L)

def up : letI := P.linearAction; Patch G P.Space :=
  letI := P.linearAction
  Patch.fromFunction (fun g => (⟨_,lands g⟩ : P.Space))
    (fun g h => Subtype.ext (P.cocycle b g h))

abbrev quotient := P.Space ⧸ P.translations

theorem value_up (g : G) : letI := P.linearAction
    ((P.up b lands).error g).val = P.error b g := by
  letI := P.linearAction
  unfold up
  rw [Patch.fromFunction_value]

abbrev descent := letI := P.linearAction
  (P.up b lands).bySpace P.translation_stable

def goal : P.Space ⧸ P.translations :=
  QuotientAddGroup.mk' P.translations (⟨_,target⟩ : P.Space)

theorem equation_iff (g : G) :
    letI := P.linearAction
    letI := (P.descent b lands).act
    P.Equation b c g ↔ (P.descent b lands).descend.error g = P.goal b c target := by
  letI := P.linearAction
  let T := P.descent b lands
  letI := T.act
  have e := T.down g
  change T.descend.error g = _ at e
  change P.project (P.error b g) = P.project (c-b) ↔ T.descend.error g = _
  rw [e,goal]
  exact (QuotientAddGroup.eq_iff_sub_mem).trans
    (Iff.trans (by
      change P.error b g - (c-b) ∈ (imageRows P.L).range ↔
        ((P.up b lands).error g).val - (c-b) ∈ (imageRows P.L).range
      rw [P.value_up]) QuotientAddGroup.eq_iff_sub_mem.symm)

end Action
end QIso.Shifts
