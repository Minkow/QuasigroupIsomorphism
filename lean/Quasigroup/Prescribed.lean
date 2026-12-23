import Quasigroup.VectorForms
import Quasigroup.RestrictReply

/-! Projection to the signed first component transports bilinear
forms and all prescribed vectors. Every solution lifts with sign
one, in both even and odd characteristic. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence.Vector
open Module LinearMap Pairing
universe u v w t
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {ι : Type w} {σ : Type t}

variable (J : Pairing k V) (A B : Forms k V ι) (v w : σ → V)

variable (g : group k V) (h : enlarged J A B v w g.val)

theorem scaled (D : LinearMap.BilinForm k V) (x y : V) :
    D ((projection g).val x) ((projection g).val y) = D (part g x) (part g y) := by
  change D (sign g • part g x) (sign g • part g y) = _
  rw [D.smul_left,D.smul_right,← mul_assoc,square,one_mul]

include h in
theorem compare_down : actual J A B v w (projection g) := by
  have keeps : J.keeps (projection g) := by
    intro x y
    have m := h.1 (x,0) (y,0)
    rw [fixed,fixed] at m
    change J.form (part g x) (part g y) + 0*0 = J.form x y + 0*0 at m
    rw [scaled]
    exact add_right_cancel m
  refine ⟨⟨keeps,?_⟩,?_⟩
  · intro i x y
    have m := h.2 (some (.inl i)) (x,0) (y,0)
    rw [fixed,fixed] at m
    rw [scaled]
    exact m
  intro j
  apply sub_eq_zero.mp
  apply J.reg
  intro y
  obtain ⟨x,rfl⟩ := (Ranks.equiv (projection g)).surjective y
  have m := h.2 (some (.inr j)) (0,1) (x,0)
  rw [fixed] at m
  change 1 * J.form (v j) x = sign g * J.form (w j) (part g x) at m
  rw [one_mul] at m
  change J.form ((projection g).val (v j) - w j) ((projection g).val x) = 0
  rw [J.form.sub_left,keeps,m]
  change _ - J.form (w j) (sign g • part g x) = 0
  rw [J.form.smul_right,sub_self]

theorem cover (a : (End k V)ˣ) :
    actual J A B v w a ↔ ∃ t : group k V,
      1 * projection t = a ∧ enlarged J A B v w t.val := by
  constructor
  · intro t
    have z := compare_up J A B v w a t
    have m := contained J A B v w _ z
    exact ⟨⟨_,m⟩,(one_mul _).trans (sign_one a m),z⟩
  rintro ⟨t,e,b⟩
  rw [one_mul] at e
  rw [← e]
  exact compare_down J A B v w t b

open Glue

def extract (w₀ : (wide J).Result (decorate J A v) (decorate J B w)) :
    {r : Reply (End k V)ˣ // r.Correct (actual J A B v w)} :=
  let pulled := Reply.narrow (group k V) w₀.val w₀.property (contained J A B v w)
  ⟨_,pulled.property.send projection 1 (cover J A B v w)⟩

end QIso.Congruence.Vector
