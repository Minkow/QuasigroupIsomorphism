import Supplement.PolarPair.Levi
import Supplement.LowPolar.Split

/-!
# Two distinct perpendicular vectors of nonzero norm

Each chosen vector lives in its own hyperbolic pair. The same
argument applies to a marked refinement in characteristic two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LowPolar
open Module Submodule Polar Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V]
open Subgroup Overlap
variable {O : Model K V} {n : ℕ}
  {T : Type v} [Group T]

open PolarPair

omit [Finite K] [Finite V] in
theorem coefficient (C : Chart O n) (u : ∃ x, O.N x ≠ 0) :
    ∃ t : K, ∀ i, O.N (F C i + t • E C i) ≠ 0 := by
  obtain ⟨x,k⟩ := u
  cases m : O.marked with
  | true =>
    refine ⟨1,fun i => ?_⟩
    rw [Model.N,m,if_pos rfl,one_smul,(O.extra m).2.2,(singF C i).2,(singE C i).2,
      FE,if_pos rfl,zero_add,zero_add]
    exact one_ne_zero
  | false =>
    obtain ⟨t,b⟩ := (O.plain m).2 x
    refine ⟨t,fun i => ?_⟩
    rw [Model.N,m,if_neg (by decide)] at k ⊢
    rw [O.B.add_left,O.B.add,O.B.add,FF,O.B.scale,FE,if_pos rfl,
      O.swap (F C i) (t • E C i),O.B.scale,FE,if_pos rfl,
      O.B.scale_left,O.B.scale,EE,mul_zero,mul_zero,mul_one]
    intro z
    apply k
    linear_combination b - z

omit [Finite K] [Finite V] in
theorem directions (C : Chart O 2) (u : ∃ x, O.N x ≠ 0) :
    ∃ v w, O.N v ≠ 0 ∧ O.N w ≠ 0 ∧ w ∉ (K ∙ v) ∧ O.B w v = 0 := by
  obtain ⟨t,l⟩ := coefficient C u
  refine ⟨_,_,l 0,l 1,?_,?_⟩
  · intro m
    obtain ⟨a,f⟩ := mem_span_singleton.mp m
    have b := congrArg (fun x => O.B x (E C 1)) f
    simp [O.B.add_left,O.B.scale_left,FE,EE] at b
  simp [O.B.add,O.B.add_left,O.B.scale_left,O.B.scale,EF,FE,FF,EE]

end QIso.Supplement.LowPolar
