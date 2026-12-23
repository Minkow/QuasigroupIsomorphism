import Quasigroup.HyperbolicTrace

/-! One pure endpoint is enough. Recover the two projections of the other endpoint, then correct their product by a trace. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

theorem Pure.perp (p : Pure a) (e : s.form a u = 0) :
    s.form a (high u.1) = 0 ∧ s.form a (low u.2) = 0 := by
  have h := s.add_form a (high u.1) (low u.2)
  rw [parts,e] at h
  rcases p with t|t
  · have k : s.form a (high u.1) = 0 := by rw [t,high_high]
    rw [k,zero_add] at h
    exact ⟨k,h.symm⟩
  have k : s.form a (low u.2) = 0 := by rw [t,low_low]
  rw [k,add_zero] at h
  exact ⟨h.symm,k⟩

variable {P : Subgroup (Aut I K)}

theorem Known.attach (h : Known s S P) (e : Split s S)
    (big : 2*(S.length+1) < Fintype.card I)
    (ha : Free s S a) (hu : Free s S u) (pa : Pure a) (d : Flat s a u) :
    d.aut ∈ P := by
  obtain ⟨f,g⟩ := e u hu
  obtain ⟨i,j⟩ := pa.perp d.perp
  have p : Flat s a (high u.1) := ⟨d.fst,null_high _ _,i⟩
  have q : Flat s a (low u.2) := ⟨d.fst,null_low _ _,j⟩
  have mp := h ha f pa (Or.inl rfl) p
  have mq := h ha g pa (Or.inr rfl) q
  obtain ⟨t,z⟩ := decomposed p.snd q.snd (by rw [parts]; exact d.snd)
  obtain ⟨r,m,c⟩ := h.trace ha pa d.fst big t
  have eq : r * (p.aut*q.aut) = d.aut := by
    apply LinearEquiv.ext
    intro w
    change r ((p.aut*q.aut) w) = _
    have u : s.form a ((p.aut*q.aut) w) = s.form a w := (p.first _).trans (q.first w)
    rw [c,z,u,product p q,parts,d.eval,neg_smul]
    abel
  rw [←eq]
  exact P.mul_mem m (P.mul_mem mp mq)

end QIso.Hyperbolic

