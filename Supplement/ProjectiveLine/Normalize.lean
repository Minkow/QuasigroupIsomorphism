import Supplement.ProjectiveLine.Chart

/-!
# Normalizing the three marked points

Choose the target vectors so that the induced affine bijection
fixes zero and one. Their common scalar remains immaterial.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.ProjectiveLine
open Module Submodule Recognition Realization Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
namespace Chart
variable (C D : Chart K V)
  {e : OrdinaryPoint K V ≃ OrdinaryPoint K V}

theorem zero_mem : C.y ∈ (C.point 0).line := by simpa using C.mem 0

theorem one_mem : C.x + C.y ∈ (C.point 1).line := by simpa using C.mem 1

theorem at_zero {Y : OrdinaryPoint K V} (m : C.y ∈ Y.line) : C.point 0 = Y :=
  (C.point 0).same _ C.apart.nz C.zero_mem m

variable [Finite V] (dim : finrank K V = 2)
include dim

theorem three_points {X Y Z : OrdinaryPoint K V} (a : X ≠ Y) (b : Z ≠ X) (c : Z ≠ Y) :
    ∃ R : Chart K V, X = R.infinity ∧ Y = R.point 0 ∧ Z = R.point 1 := by
  have ap : Apart K X.vec Y.vec := by
    unfold Apart
    rw [←X.span_eq]
    exact Point.distinct a.symm
  let R : Chart K V := ⟨X.vec,Y.vec,X.nz,ap⟩
  obtain ⟨r,s,t⟩ := R.expand dim Z.vec
  change r • X.vec + s • Y.vec = _ at t
  have m : r ≠ 0 := by
    intro z
    rw [z,zero_smul,zero_add] at t
    exact Point.distinct c (t ▸ Y.line.smul_mem s Y.mem)
  have n : s ≠ 0 := by
    intro z
    rw [z,zero_smul,add_zero] at t
    exact Point.distinct b (t ▸ X.line.smul_mem r X.mem)
  let D : Chart K V := ⟨r • X.vec,s • Y.vec,smul_ne_zero m X.nz,out_scale (scale_out ap r) n⟩
  refine ⟨D,X.same _ D.nz (X.line.smul_mem r X.mem) D.top_mem,
    (D.at_zero (Y.line.smul_mem s Y.mem)).symm, Z.same _ Z.nz Z.mem ?_⟩
  exact t ▸ D.one_mem

theorem normalized [Finite K] (e : OrdinaryPoint K V ≃ OrdinaryPoint K V) :
    ∃ (R : Chart K V) (f : K ≃ K), e C.infinity = R.infinity ∧
      (∀ t, e (C.point t) = R.point (f t)) ∧ f 0 = 0 ∧ f 1 = 1 := by
  obtain ⟨R,z,r,s⟩ := three_points dim (e.injective.ne (C.not_top 0).symm)
    (e.injective.ne (C.not_top 1)) (e.injective.ne (C.injective.ne one_ne_zero))
  have rep (t : K) : ∃ a, R.point a = e (C.point t) :=
    R.finite_point dim (fun h => C.not_top t (e.injective (h.trans z.symm)))
  choose f h using rep
  have i : Function.Injective f := by
    intro a b d
    exact C.injective (e.injective ((h a).symm.trans ((congrArg R.point d).trans (h b))))
  exact ⟨R,Equiv.ofBijective f ⟨i,Finite.surjective_of_injective i⟩,z,fun t => (h t).symm,
    R.injective ((h 0).trans r),R.injective ((h 1).trans s)⟩

end Chart
end QIso.Supplement.ProjectiveLine
