import Supplement.OddRadical

/-!
# The symplectic action on the quotient by the polar radical

The natural action descends to a faithful action on the quotient.
The correction needed to lift any symplectic map is linear because its
square has zero polarization.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.OddForm
open Module Submodule Sesqui
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V] (O : OddForm K V)

def actionMap (g : quadraticGroup K O.q) : O.space →ₗ[K] O.space :=
  O.π.comp (g.val.toLinearMap.comp O.pick)

theorem acts (g : quadraticGroup K O.q) (x : V) :
    O.actionMap g (O.π x) = O.π (g.val x) := by
  have h : O.π (O.pick (O.π x)-x) = 0 := by rw [map_sub,O.picked,sub_self]
  have u := O.fixes g _ h
  rw [map_sub] at u
  change O.π (g.val (O.pick (O.π x))) = _
  rw [←sub_eq_zero,←map_sub,u,h]

def action (g : quadraticGroup K O.q) : O.space ≃ₗ[K] O.space where
  __ := O.actionMap g
  invFun := O.actionMap g⁻¹
  left_inv := by
    intro t
    obtain ⟨x,rfl⟩ := O.rad.mkQ_surjective t
    change O.actionMap g⁻¹ (O.actionMap g (O.π x)) = O.π x
    rw [O.acts,O.acts]
    exact congrArg O.π (g.val.symm_apply_apply _)
  right_inv := by
    intro t
    obtain ⟨x,rfl⟩ := O.rad.mkQ_surjective t
    change O.actionMap g (O.actionMap g⁻¹ (O.π x)) = O.π x
    rw [O.acts,O.acts]
    exact congrArg O.π (g.val.apply_symm_apply _)

theorem action_proj (g : quadraticGroup K O.q) (x : V) :
    O.action g (O.π x) = O.π (g.val x) := O.acts g x

def project : quadraticGroup K O.q →* O.alternating.iso where
  toFun g := ⟨O.action g,by
    intro u v
    obtain ⟨x,rfl⟩ := O.rad.mkQ_surjective u
    obtain ⟨y,rfl⟩ := O.rad.mkQ_surjective v
    change O.alternating (O.action g (O.π x)) (O.action g (O.π y)) = O.alternating (O.π x) (O.π y)
    rw [O.action_proj,O.action_proj,O.alternating_proj,O.alternating_proj,O.preserves]⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro u
    obtain ⟨x,rfl⟩ := O.rad.mkQ_surjective u
    exact O.action_proj 1 x
  map_mul' g h := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro u
    obtain ⟨x,rfl⟩ := O.rad.mkQ_surjective u
    change O.action (g*h) (O.π x) = O.action g (O.action h (O.π x))
    rw [O.action_proj,O.action_proj,O.action_proj]
    rfl

theorem faithful : Function.Injective O.project := by
  intro f g e
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  apply O.unique
  · rw [←O.action_proj,←O.action_proj]
    exact DFunLike.congr_fun (congrArg Subtype.val e) _
  exact (f.property x).trans (g.property x).symm

theorem square_injective {x y : K} (two : (2 : K) = 0) (e : x*x = y*y) : x = y := by
  rcases mul_self_eq_mul_self_iff.mp e with r|r
  · exact r
  exact r.trans (neg_eq_iff_add_eq_zero.mpr (by rw [←two_mul,two,zero_mul]))

theorem correction [Finite K] (L : V →ₗ[K] V) (isom : ∀ x y, O.B (L x) (L y) = O.B x y) :
    ∃ f : Dual K V, ∀ x, f x * f x = O.q x - O.q (L x) := by
  choose f h using fun x => Quadratic.square_root O.two (O.q x - O.q (L x))
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ },h⟩
  · intro x y
    apply square_injective O.two
    rw [h,map_add,O.polar,O.polar,isom]
    rw [show (f x+f y)*(f x+f y) = f x*f x + 2*f x*f y + f y*f y by ring,h,h,O.two]
    ring
  intro a x
  apply square_injective O.two
  change f (a • x) * f (a • x) = a * f x * (a * f x)
  rw [h,map_smul,O.hom,O.hom,show a*f x*(a*f x) = a*a*(f x*f x) by ring,h]
  ring

end QIso.Supplement.OddForm
