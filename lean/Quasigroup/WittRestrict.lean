import Quasigroup.WittPlane

/-! The orthogonal summand inherits the marked refinement. Only on a marked branch do we use the identity for q on a hyperbolic plane. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Polar
open Module Parabolic Sesqui
universe v
variable {K X : Type v} [Field K] [AddCommGroup X] [Module K X]

variable {O : Model K X} (P : Pair O)

namespace Pair

def residual : Model K P.part.rest where
  s := O.s
  B := P.part.reduced
  q x := O.q x.val
  marked := O.marked
  twist := O.twist
  sign := O.sign
  plain h := by
    obtain ⟨e,f⟩ := O.plain h
    exact ⟨by rw [e]; rfl,fun x => f x.val⟩
  extra h := by
    obtain ⟨e,f,g⟩ := O.extra h
    exact ⟨e,fun a x => f a x.val,fun x y => g x.val y.val⟩

theorem qput (t : O.marked = true) (a : K × K) : O.q (P.put a) = a.1 * a.2 := by
  obtain ⟨sk,h,g⟩ := O.extra t
  change O.q (a.1 • P.u + a.2 • P.v) = _
  rw [g,h,h,P.qu,P.qv,O.B.scale_left,O.twist,sk.identity,O.B.scale,P.uv,sk.eta]
  ring

theorem split_q (t : O.marked = true) (a : K × K) (x : P.part.rest) :
    O.q (P.part.split (a,x)) = a.1 * a.2 + P.residual.q x := by
  have e := (P.part.orth _).mp x.property a
  rw [P.part.apply,(O.extra t).2.2,e,add_zero]
  exact congrArg (· + O.q x.val) (P.qput t a)

def project : X →ₗ[K] P.part.rest :=
  (LinearMap.snd K _ _).comp P.part.split.symm.toLinearMap

theorem recover (x : X) : P.part.split (P.read x,P.project x) = x :=
  P.part.split.apply_symm_apply x

theorem focus (x : X) (h : O.B P.u x = 0) :
    P.part.split ((O.B P.v x,0),P.project x) = x := by
  have e := P.recover x
  rwa [P.coords,h,mul_zero] at e

theorem restrict_form (x y : X) (h : O.B P.u x = 0) (k : O.B P.u y = 0) :
    P.residual.B (P.project x) (P.project y) = O.B x y := by
  have d := P.part.separate (O.B P.v x,0) (O.B P.v y,0) (P.project x) (P.project y)
  rw [P.focus x h,P.focus y k] at d
  simp only [plane,map_zero,mul_zero,zero_mul,sub_zero,zero_add] at d
  exact d.symm

theorem restrict_q (x : X) (h : O.B P.u x = 0) : P.residual.q (P.project x) = O.q x := by
  cases t : O.marked with
  | false =>
    change O.q _ = O.q _
    rw [(O.plain t).1]
    rfl
  | true =>
    have l := P.split_q t (O.B P.v x,0) (P.project x)
    rw [P.focus x h,mul_zero,zero_add] at l
    exact l.symm

end Pair

end QIso.Polar

