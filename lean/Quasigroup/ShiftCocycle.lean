import Quasigroup.ShiftEquation
import Quasigroup.AffineQuotient

/-! Image of the whole translation layer on shifts. We may
use the full vector group to make the final corrections. -/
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

def linearAll : DistribMulAction G (I → R) where
  smul := P.linear
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  one_smul v := funext fun i => by
    change v (P.perm (1:G)⁻¹ i) = v i
    rw [inv_one,map_one,Equiv.Perm.one_apply]
  mul_smul g h v := funext fun i => by
    change v (P.perm (g*h)⁻¹ i) = v (P.perm h⁻¹ (P.perm g⁻¹ i))
    rw [mul_inv_rev,map_mul,Equiv.Perm.mul_apply]

def allPatch (b : I → R) : letI := P.linearAll; Patch G (I → R) :=
  letI := P.linearAll
  Patch.fromFunction (P.error b) (P.cocycle b)

theorem value_all (b : I → R) : letI := P.linearAll; (P.allPatch b).error = P.error b :=
  letI := P.linearAll
  funext fun g => Patch.fromFunction_value _ _ g

structure Layer (N : Subgroup G) : Prop where
  fix : ∀ g ∈ N, P.perm g = 1
  offset : ∀ g ∈ N, ∃ a, P.offset g = imageRows P.L a
  lift : ∀ a, ∃ g ∈ N, P.offset g = imageRows P.L a

namespace Layer
variable {P} {N : Subgroup G} (d : P.Layer N)
include d

theorem at_kernel {n : G} (m : n ∈ N) (b : I → R) : P.error b n = P.offset n := by
  funext i
  have k := P.move_apply n b i
  rw [d.fix n m,Equiv.Perm.one_apply] at k
  rw [error,Pi.sub_apply,k,add_sub_cancel_left]

variable [N.Normal]

theorem quiet : letI := P.linearAll; Patch.Quiet (QuotientGroup.mk' N) (I → R) := by
  letI := P.linearAll
  apply Patch.quotient_quiet
  intro g m x
  change P.linear g x = x
  funext i
  rw [linear,map_inv,d.fix _ m,inv_one]
  rfl

theorem image (b : I → R) : letI := P.linearAll
    d.quiet.image (P.allPatch b) = (imageRows P.L).range := by
  letI := P.linearAll
  ext v
  change (∃ g ∈ (QuotientGroup.mk' N).ker, (P.allPatch b).error g = v) ↔ _
  rw [QuotientGroup.ker_mk',P.value_all]
  constructor
  · rintro ⟨g,h,rfl⟩
    obtain ⟨a,e⟩ := d.offset g h
    exact ⟨a,(d.at_kernel h b |>.trans e).symm⟩
  rintro ⟨a,rfl⟩
  obtain ⟨g,h,e⟩ := d.lift a
  exact ⟨g,h,(d.at_kernel h b).trans e⟩

theorem equation (b c : I → R) (g : G) : letI := P.linearAll
    P.Equation b c g ↔
    ((P.allPatch b).congruence (d.quiet.stable (P.allPatch b)) (c-b)).accepts g := by
  letI := P.linearAll
  refine QuotientAddGroup.eq_iff_sub_mem.trans ?_
  change _ ↔ (P.allPatch b).error g - (c-b) ∈ d.quiet.image (P.allPatch b)
  rw [P.value_all,d.image]

end Layer

end Action
end QIso.Shifts
