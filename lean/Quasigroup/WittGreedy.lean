import Quasigroup.WittRestrict

/-! Every first pair leaves enough room. Restrict the witness by just one equation, chosen according as its first vector already lies in the witness or not. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Polar
open Module Parabolic Sesqui
universe v
variable {K X : Type v} [Field K] [AddCommGroup X] [Module K X]

variable {O : Model K X} (P : Pair O)

namespace Pair

variable (L : Submodule K X)

def cut : L →ₗ[K] K :=
  (O.B.right (if P.u ∈ L then P.v else P.u)).domRestrict L

def lower : LinearMap.ker (P.cut L) →ₗ[K] P.part.rest :=
  (P.project.comp L.subtype).comp (LinearMap.ker (P.cut L)).subtype

theorem vanishing (p : ∀ x ∈ L, ∀ y ∈ L, O.B x y = 0)
    (x : LinearMap.ker (P.cut L)) : O.B P.u x.val.val = 0 := by
  by_cases h : P.u ∈ L
  · exact p _ h _ x.val.property
  have e := LinearMap.mem_ker.mp x.property
  change O.B (if P.u ∈ L then P.v else P.u) x.val.val = 0 at e
  rw [if_neg h] at e
  exact e

theorem lower_injective (p : ∀ x ∈ L, ∀ y ∈ L, O.B x y = 0) :
    Function.Injective (P.lower L) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  have a := P.focus _ (P.vanishing L p x)
  change P.project x.val.val = 0 at h
  rw [h,P.part.apply,Submodule.coe_zero,add_zero] at a
  change O.B P.v x.val.val • P.u + (0:K) • P.v = x.val.val at a
  rw [zero_smul,add_zero] at a
  suffices b : O.B P.v x.val.val = 0 by
    rw [b,zero_smul] at a
    exact Subtype.ext (Subtype.ext a.symm)
  by_cases u : P.u ∈ L
  · have e := LinearMap.mem_ker.mp x.property
    change O.B (if P.u ∈ L then P.v else P.u) x.val.val = 0 at e
    rw [if_pos u] at e
    exact e
  by_contra b
  have d := L.smul_mem (O.B P.v x.val.val)⁻¹ x.val.property
  have f := congrArg ((O.B P.v x.val.val)⁻¹ • ·) a
  simp only [inv_smul_smul₀ b] at f
  exact u (f.symm ▸ d)

theorem room [FiniteDimensional K X] {n : ℕ} (r : Room O (n+1)) :
    Room P.residual n := by
  obtain ⟨U,b,p,q⟩ := r
  refine ⟨LinearMap.range (P.lower U),?_,?_,?_⟩
  · have h := LinearMap.finrank_range_add_finrank_ker (P.cut U)
    have a := (LinearMap.range (P.cut U)).finrank_le
    rw [finrank_self] at a
    refine le_trans (b := finrank K (LinearMap.ker (P.cut U))) (by omega) ?_
    apply LinearMap.finrank_le_finrank_of_injective
      (f := (P.lower U).rangeRestrict)
    exact fun _ _ e => P.lower_injective U p (congrArg Subtype.val e)
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact (P.restrict_form _ _ (P.vanishing U p x) (P.vanishing U p y)).trans
      (p _ x.val.property _ y.val.property)
  rintro _ ⟨x,rfl⟩
  exact (P.restrict_q _ (P.vanishing U p x)).trans (q _ x.val.property)

end Pair

end QIso.Polar

