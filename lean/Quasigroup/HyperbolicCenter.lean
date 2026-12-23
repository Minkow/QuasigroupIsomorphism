import Quasigroup.HyperbolicGroup

/-! The noncommutativity of moves with a common first direction gives precisely a trace in the center. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

theorem product (p : Flat s a u) (q : Flat s a v) (z : V I K) :
    (p.aut*q.aut) z = move s a (u+v) z +
      (-(s.σ (s.form a z) * s.form v u)) • a := by
  change move s a u (move s a v z) = _
  rw [move,q.first,move,s.form_add,s.form_add,scale,scale,p.perp,mul_zero,
    add_zero,move,s.add_form,smul_add,neg_add,neg_add,add_smul,add_smul]
  abel

theorem exchange (p : Flat s a u) (q : Flat s a v) (z : V I K) :
    (p.aut*q.aut) z = (q.aut*p.aut) z +
      (s.σ (s.form a z) * (s.form u v + s.star (s.form u v))) • a := by
  rw [product p q,product q p,add_comm v u,flip s u v]
  have e : -(s.σ (s.form a z) * (-s.η * s.σ (s.form u v))) =
      -(s.σ (s.form a z) * s.form u v) +
      s.σ (s.form a z) * (s.form u v + s.star (s.form u v)) := by
    simp only [Shape.star,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    ring
  rw [e,add_smul,add_assoc]

theorem central (p : Flat s a u) (q : Flat s a v) (z : V I K) :
    (p.aut*q.aut*(q.aut*p.aut)⁻¹) z = z +
      (s.σ (s.form a z) * (s.form u v + s.star (s.form u v))) • a := by
  have f (w : V I K) : s.form a ((q.aut*p.aut) w) = s.form a w :=
    (q.first _).trans (p.first w)
  obtain ⟨w,rfl⟩ := (q.aut*p.aut).surjective z
  change (p.aut*q.aut) ((q.aut*p.aut)⁻¹ ((q.aut*p.aut) w)) = _
  rw [cancel',f,exchange p q]

end QIso.Hyperbolic

