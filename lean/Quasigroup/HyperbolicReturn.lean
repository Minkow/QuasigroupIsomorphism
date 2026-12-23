import Quasigroup.HyperbolicSix

/-! Conjugate an entire subgroup into the complement. The short word will commute with the chosen change of coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

theorem conjugate {T : List (V I K)} (e : Safe s h)
    (send : ∀ u, Free s S u → Free s T (h u)) (m : g ∈ group s S) :
    h*g*h⁻¹ ∈ group s T := by
  change MulAut.conj h g ∈ _
  unfold group at m
  induction m using Subgroup.closure_induction with
  | mem g z =>
    obtain ⟨u,v,a,b,f,rfl⟩ := z
    rw [MulAut.conj_apply,e.transport]
    exact (e.flat f).mem (send _ a) (send _ b)
  | one => rw [map_one]; exact (group _ _).one_mem
  | mul _ _ _ _ a b => rw [map_mul]; exact (group _ _).mul_mem a b
  | inv _ _ a => rw [map_inv]; exact (group _ _).inv_mem a

theorem back (e : h ∈ group s S) (ua : h a = x) (ub : h b = y) (c : Commute g h)
    (m : g ∈ group s (x::y::S)) : g ∈ group s (a::b::S) := by
  have send (u : V I K) (p : Free s (x::y::S) u) : Free s (a::b::S) (h⁻¹ u) := by
    obtain ⟨p₁,p⟩ := p.of_cons
    obtain ⟨p₂,p⟩ := p.of_cons
    have d : Free s S (h⁻¹ u) := still ((group s S).inv_mem e) p
    exact (d.cons (by rw [←(safe e).form,cancel,ub,p₂])).cons
      (by rw [←(safe e).form,cancel,ua,p₁])
  have t := conjugate (safe e).inv send m
  rw [inv_inv,mul_assoc,c.eq,inv_mul_cancel_left] at t
  exact t

end QIso.Hyperbolic

