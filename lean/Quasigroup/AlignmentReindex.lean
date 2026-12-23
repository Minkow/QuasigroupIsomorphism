import Quasigroup.AlignmentKernels

/-! An isomorphism over a common source carries the whole central preimage. No lift of a simple group is assumed in this elementary step. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Alignment
open Subgroup Twins Moving BlockTest Separation
universe u v w z r
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {X : Type z} [AddCommGroup X] {Y : Type r} [AddCommGroup Y] {p : ℕ} [Fact p.Prime]

variable {f : G →* A} {g : G →* B}

theorem reindex (a : Function.Surjective f) (b : Function.Surjective g) (ker : f.ker = g.ker) :
    ∃ e : A ≃* B, ∀ x, e (f x) = g x := by
  let U := QuotientGroup.quotientKerEquivOfSurjective f a
  let V := QuotientGroup.quotientKerEquivOfSurjective g b
  refine ⟨U.symm.trans ((QuotientGroup.quotientMulEquivOfEq ker).trans V),fun x => ?_⟩
  have h : U.symm (f x) = QuotientGroup.mk x := U.symm_apply_apply (QuotientGroup.mk x)
  rw [MulEquiv.trans_apply,MulEquiv.trans_apply,h,QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

theorem centers (e : A ≃* B) (h : ∀ x, e (f x) = g x) :
    (center A).comap f = (center B).comap g := by
  ext x
  rw [mem_comap,mem_comap,←h,mem_center_iff,mem_center_iff]
  constructor
  · intro t z
    obtain ⟨z,rfl⟩ := e.surjective z
    rw [←map_mul,←map_mul,t]
  intro t z
  apply e.injective
  rw [map_mul,map_mul,t]

end QIso.Alignment

