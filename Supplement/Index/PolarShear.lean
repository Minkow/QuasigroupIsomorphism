import Supplement.Index.PolarMove

/-!
# The two changed parameters of a polar shear

Dividing by the ordered pairing gives the prescribed coefficient.
The involution on the other coefficient is left intact, including
when the form has a quadratic refinement.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index.Isometric
open Module Subgroup Recognition Isometry PolarPair
open Polar hiding step
universe u w
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z : V} {I : Type} {b c d : Bool} {i j k : I}
namespace Axes
variable (D : Axes O I) [Finite K] [Finite V] (hi : 35 < finrank K V)

theorem paired : Root.Paired (D.root hi) := by
  intro b c i j n a
  let y := D.v (!c) j
  let z := D.v b i
  let r := a / O.B y (D.v c j)
  have e : O.B y z = 0 := D.zero _ _ _ _ (Or.inr n)
  obtain ⟨g,h⟩ := derived_root hi (D.good (!c) j) ((D.good b i).scale r)
    (by change O.B y (r • z) = 0; rw [O.B.scale,e,mul_zero])
  change Short O y (r • z) g.val at h
  have gx : g.val D.x = D.x := h.slide.fixes (O.B.flip_zero (D.orth _ _))
    (by rw [O.B.scale_left,O.B.flip_zero (D.orth b i),mul_zero])
  have p : g.val (D.v c j) = D.v c j + a • z := by
    have q : O.B y (D.v c j)*r = a := mul_div_cancel₀ a (D.dual c j)
    have u : O.B z (D.v c j) = 0 := D.zero _ _ _ _ (Or.inr n.symm)
    rw [h,Recognition.step,smul_smul,q,O.B.scale_left,u,mul_zero,mul_zero,zero_smul,add_zero]
  have t := h.slide.perp (D.zero (!c) j (!b) i (Or.inr n))
  have f (d : Bool) (k : I) (u : d ≠ c ∨ k ≠ j) (v : d ≠ !b ∨ k ≠ i) :
      g.val (D.v d k) = D.v d k := by
    apply h.slide.fixes
    · exact D.zero _ _ _ _ (by simpa using u)
    · rw [O.B.scale_left,D.zero _ _ _ _ v,mul_zero]
  exact ⟨g,D.normal hi gx n p t f,fun s => D.shifted hi gx n.symm p s,
    fun d k u v s => D.fixed hi gx (f d k u v) s⟩

end Axes
end QIso.Supplement.Index.Isometric
