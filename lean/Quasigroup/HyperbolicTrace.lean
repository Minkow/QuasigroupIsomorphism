import Quasigroup.HyperbolicCenter
import Quasigroup.HyperbolicBracket

/-! To combine nonperpendicular summands one needs a central correction. Its existence uses the quadratic condition in precisely the exceptional trace case. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

theorem decomposed (c : Null s u) (d : Null s v) (e : Null s (u+v)) :
    ∃ t : K, t + s.star t = s.form v u := by
  apply s.traced
  · have h := e.polar
    rw [s.form_add,s.add_form,s.add_form,c.polar,d.polar,add_zero,zero_add,flip s v u] at h
    change s.η * s.σ (s.form v u) = _
    rw [neg_mul,neg_add_eq_zero] at h
    exact h
  intro sk
  have f := e.quad sk
  rw [add_comm,polar sk,d.quad sk,c.quad sk,zero_add,zero_add] at f
  exact f

def Known (s : Shape K) (S : List (V I K)) (P : Subgroup (Aut I K)) : Prop :=
  ∀ {u v}, Free s S u → Free s S v → Pure u → Pure v → ∀ t : Flat s u v, t.aut ∈ P

variable {P : Subgroup (Aut I K)}

theorem Known.trace (h : Known s S P) (m : Free s S a) (pa : Pure a) (na : Null s a)
    (big : 2*(S.length+1) < Fintype.card I) (t : K) :
    ∃ g ∈ P, ∀ z, g z = z + (s.σ (s.form a z) * (t+s.star t)) • a := by
  obtain ⟨x,y,d,p,q⟩ := spare s (a::S) (by simpa only [List.length_cons] using big)
  obtain ⟨ax,sx⟩ := p.of_cons
  obtain ⟨ay,sy⟩ := q.of_cons
  have r : Flat s a (high (t • x)) := by
    rw [high_smul]
    exact (show Flat s a (high x) from ⟨na,d.fst,symm ax⟩).right t
  have f : Flat s a (low y) := ⟨na,d.snd,symm ay⟩
  have u := h m (show Free s S (high (t • x)) by rw [high_smul]; exact sx.smul t)
    pa (Or.inl rfl) r
  have v := h m sy pa (Or.inr rfl) f
  have e : s.form (high (t • x)) (low y) = t := by rw [high_smul,scale,d.unit,mul_one]
  refine ⟨_,P.mul_mem (P.mul_mem u v) (P.inv_mem (P.mul_mem v u)),?_⟩
  intro z
  rw [central r f,e]

end QIso.Hyperbolic

