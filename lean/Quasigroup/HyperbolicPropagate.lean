import Quasigroup.HyperbolicFacing

/-! A single root whose conjugates of the mixed group are available propagates to any fresh endpoint. The root itself need not belong to the subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}
variable {P : Subgroup (Aut I K)} {d : Bool}

theorem Flat.transport_join (p : Flat s a u) (q : Flat s b v) (d : Flat s u v)
    (t : Pair s a b) (ub : s.form u b = 0) (av : s.form a v = 0)
    (m : p.aut*q.aut*p.aut⁻¹ ∈ P) (n : q.aut ∈ P) : d.aut ∈ P := by
  have mb : p.aut b = b+u := by
    rw [p.eval,move,t.unit,map_one,symm ub,neg_zero,one_smul,zero_smul,add_zero]
  have mv : p.aut v = v := p.fix av d.perp
  have z : p.aut*q.aut*p.aut⁻¹ ∈ P := m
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


def Carries (s : Shape K) (P : Subgroup (Aut I K)) (g : Aut I K) :=
  ∀ {a b}, Opp a b → ∀ t : Flat s a b, g*t.aut*g⁻¹ ∈ P

theorem Carries.base (m : Carries s P 1) (o : Opp a b) (t : Flat s a b) : t.aut ∈ P := by
  simpa only [one_mul,inv_one,mul_one] using m o t

theorem Carries.of_mem (m : Carries s P 1) (n : g ∈ P) : Carries s P g :=
  fun o t => P.mul_mem (P.mul_mem n (m.base o t)) (P.inv_mem n)

theorem Carries.step (m : Carries s P 1) (ta : Faces d a) (tb : Faces (!d) b)
    (tu : Faces d u) (tv : Faces d v) (pair : Pair s a b)
    (ub : s.form u b = 0) (vb : s.form v b = 0)
    (h : Carries s P (ta.flat tu s).aut) :
    (tu.flat tv s).aut ∈ P :=
  (ta.flat tu s).transport_join ⟨pair.snd,(tu.flat tv s).snd,symm vb⟩ (tu.flat tv s)
    pair ub (ta.flat tv s).perp (h (tb.opp tv) _) (m.base (tb.opp tv) _)

end QIso.Hyperbolic

