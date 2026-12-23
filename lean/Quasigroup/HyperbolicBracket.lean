import Quasigroup.HyperbolicComplete

/-! Build a missing root by conjugating through a pair. Perpendicularity is needed on both sides of the pair. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

variable {P : Subgroup (Aut I K)}

theorem first_sum (p : Flat s a v) (q : Flat s u v) (e : s.form a u = 0)
    (r : Flat s (a+u) v) : p.aut*q.aut = r.aut := by
  apply LinearEquiv.ext
  intro z
  change move s a v (move s u v z) = move s (a+u) v z
  rw [move,q.second,move,s.add_form,s.add_form,scale',scale',p.perp,e,mul_zero,mul_zero,
    add_zero,add_zero,move,s.form_add,map_add,add_smul,smul_add]
  abel

theorem Flat.join (p : Flat s a u) (q : Flat s b v) (d : Flat s u v)
    (t : Pair s a b) (ub : s.form u b = 0) (av : s.form a v = 0)
    (m : p.aut ∈ P) (n : q.aut ∈ P) : d.aut ∈ P := by
  have mb : p.aut b = b+u := by
    rw [p.eval,move,t.unit,map_one,symm ub,neg_zero,one_smul,zero_smul,add_zero]
  have mv : p.aut v = v := p.fix av d.perp
  have z : p.aut*q.aut*p.aut⁻¹ ∈ P := P.mul_mem (P.mul_mem m n) (P.inv_mem m)
  rw [p.safe.transport] at z
  have r : Flat s (b+u) v := by
    have e := p.safe.flat q
    rwa [mb,mv] at e
  have w : (p.safe.flat q).aut = r.aut := by
    apply LinearEquiv.ext
    intro x
    rw [(p.safe.flat q).eval,r.eval,mb,mv]
  rw [w,← first_sum q d (symm ub) r] at z
  exact (P.mul_mem_cancel_left n).mp z

end QIso.Hyperbolic

