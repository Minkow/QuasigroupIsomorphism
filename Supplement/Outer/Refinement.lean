import Supplement.Outer.Multiplier
import Supplement.Realization.Spanning
import Supplement.ProjectiveLaw
import Supplement.Recognition.Frames

/-!
# Recovering the quadratic refinement

After the polar form has been recovered, the error in the quadratic
values is additive and invariant. It vanishes on the singular cone by
transitivity and addition along one edge at each point.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Outer
open Module Submodule Subgroup Polar Isometry
universe v
variable {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
  (O : Model K V) (hi : 9 ≤ finrank K V)
include hi

theorem invariant_zero (δ : V →+ K)
    (fixed : ∀ g : Recognition.Derived O, ∀ x, δ (g.val x) = δ x) :
    ∀ x, δ x = 0 := by
  let S := Realization.polar O hi
  have same {x y : V} (a : Realization.Vertex S x) (b : Realization.Vertex S y) :
      δ x = δ y := by
    obtain ⟨g,t⟩ := Recognition.sing_one (O := O) hi a.nz b.nz a.good b.good
    obtain ⟨u,e,_⟩ := Recognition.mimic_two O hi g x 0
    exact (fixed u x).symm.trans (congrArg δ (e.trans t))
  have zero (x : V) (m : Realization.Vertex S x) : δ x = 0 := by
    obtain ⟨y,h⟩ := S.aux (K ∙ x) ((size_line K x).trans (by decide))
    have e := h.edge m (mem_span_singleton_self _)
    have a := same e.sum e.snd
    rw [map_add] at a
    exact add_right_cancel (a.trans (zero_add _).symm)
  exact (Realization.polar_spans O hi).eq (F := δ) (H := 0) zero

theorem fixed_refinement {a : MulAut (Projectivization (fullGroup O))}
    {f : V ≃ₗ[K] V} (h : Implements a f.toAddEquiv) (b : f ∈ O.B.iso) :
    f ∈ fullGroup O := by
  refine ⟨b,?_⟩
  cases m : O.marked with
  | false =>
    intro x
    rw [(O.plain m).1]
    rfl
  | true =>
    let δ : V →+ K := {
      toFun x := O.q (f x) - O.q x
      map_zero' := by rw [map_zero,sub_self]
      map_add' x y := by
        rw [map_add,(O.extra m).2.2,(O.extra m).2.2,b x y]
        abel }
    have fix (g : Recognition.Derived O) (x : V) : δ (g.val x) = δ x := by
      obtain ⟨r,_,e⟩ := h g
      change ∀ y, f (g.val y) = r.val (f y) at e
      change O.q (f (g.val x)) - O.q (g.val x) = O.q (f x) - O.q x
      rw [e,(Recognition.inside O r.property).2,(Recognition.inside O g.property).2]
    exact fun x => sub_eq_zero.mp (invariant_zero O hi δ fix x)

theorem polar_step {a b : MulAut (Projectivization (fullGroup O))}
    (u : By (Recognition.Derived O) ⊤ a) (v : By (Recognition.Derived O) ⊤ b) :
    By (Recognition.Derived O) (fullGroup O) ⁅a,b⁆ := by
  obtain ⟨f,_,s⟩ := u
  obtain ⟨g,_,t⟩ := v
  letI : Finite (V ≃ₗ[K] V) := Trim.finite_aut
  have e := matrices_commute s t
  have l : Recognition.Derived O ≤ O.B.iso := (Recognition.inside O).trans inf_le_left
  exact ⟨_,fixed_refinement O hi e (fixed_pairing s t O.B l (Isometry.separated O hi)),e⟩

end QIso.Supplement.Outer
