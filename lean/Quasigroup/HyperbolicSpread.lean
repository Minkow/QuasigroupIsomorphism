import Quasigroup.HyperbolicPropagate

/-! Four brackets suffice, including for equal or proportional targets. Both auxiliary pairs are chosen after the targets are fixed. -/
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

def Seed (s : Shape K) (P : Subgroup (Aut I K)) (d : Bool) :=
  ∃ a b u v, ∃ (ta : Faces d a) (_ : Faces (!d) b) (tu : Faces d u) (_ : Faces (!d) v),
    Pair s a b ∧ Pair s u v ∧ s.form u b = 0 ∧ Carries s P (ta.flat tu s).aut

theorem Seed.spread (z : Seed s P d) (m : Carries s P 1) (r : 12 < Fintype.card I)
    (tx : Faces d x) (ty : Faces d y) : (tx.flat ty s).aut ∈ P := by
  obtain ⟨a,b,u,v,ta,tb,tu,tv,p,q,ub,h⟩ := z
  obtain ⟨c,f,tc,tf,w,l,n⟩ := facing s d [b,v,x,y] (by simp; omega)
  obtain ⟨k,e,tk,te,j,i,o⟩ := facing s d [b,v,x,y,c,f] (by simpa using r)
  have h₁ := m.step ta tb tu tc p ub (l b (by simp)) h
  have h₂ := m.step tu tv tc tk q (l v (by simp)) (i v (by simp)) (m.of_mem h₁)
  have h₃ := m.step tc tf tk tx w (i f (by simp)) (symm (n x (by simp))) (m.of_mem h₂)
  exact m.step tk te tx ty j (symm (o x (by simp))) (symm (o y (by simp))) (m.of_mem h₃)

theorem spanning (m : Carries s P 1) (z : ∀ d, Seed s P d) (r : 12 < Fintype.card I) :
    elementaryGroup s I ≤ P := by
  refine Known.generates ?_ Split.empty (by simp; omega)
  intro x y _ _ hx hy t
  rcases hx with a|a <;> rcases hy with b|b
  · exact (z true).spread m r (x := x) (y := y) a b
  · exact m.base (.inl ⟨a,b⟩) t
  · exact m.base (.inr ⟨a,b⟩) t
  exact (z false).spread m r (x := x) (y := y) a b

variable [DecidableEq I]

theorem carries (f : (copy s g).range ≤ P) : Carries s P g := by
  have e : Binds s (P.comap (copy s g)) [] := fun L _ => f ⟨L,rfl⟩
  intro a b o t
  exact e.mixed (by simp [Free]) (by simp [Free]) o t

end QIso.Hyperbolic

