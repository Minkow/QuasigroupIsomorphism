import Quasigroup.KeySpaceCoord

/-! Every linear functional occurs among the rows indexed by the coefficient tuples. -/
set_option autoImplicit false
namespace QIso.KeySpace
open Module Submodule CyclicField
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (D : Data G X)
    {Y : Type v} [AddCommGroup Y] {K : Type w} [Field K] [Module K Y]
    {ρ : G →* AddAut Y} (M : Data.Model D Y K ρ)
set_option maxHeartbeats 650000

def row (a : Tuple D) (x : D.V) := ∑ i, D.mul (coord D x i) (a i)

theorem evaluates (f : Y →ₗ[K] K) (x : D.V) :
    row D (M.code ∘ (fun i => f (basis D M i))) x = M.code (f (M.e x)) := by
  have h : f (M.e x) = ∑ i, (basis D M).equivFun (M.e x) i * f (basis D M i) := by
    simpa only [map_sum,map_smul,smul_eq_mul] using
      (congrArg f ((basis D M).sum_equivFun (M.e x))).symm
  simp only [row,coord_eq D M,Function.comp_apply,M.product,h,map_sum]

theorem realizes (f : Y →ₗ[K] K) :
    ∃ a ∈ tuples D, row D a = fun x => M.code (f (M.e x)) :=
  ⟨_,(key_words D M _).mpr ⟨_,rfl⟩,funext (evaluates D M f)⟩

include M in
theorem unit_ne : D.unit ≠ 0 := by
  rw [←M.one]
  exact (map_ne_zero_iff M.code M.injective).mpr one_ne_zero

end QIso.KeySpace

