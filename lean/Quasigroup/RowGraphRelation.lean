import Quasigroup.RowGraphProduct

/-! A generated relation represents an extension precisely when both projections are injective and each pair is allowed. Existence of a function off the row is irrelevant. -/
set_option autoImplicit false
namespace QIso.RowGraph
open Glue Equiv Function
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
    (P : Table α) (Q : Table β) (e : α ≃ β) (A : Set α)
set_option maxHeartbeats 2800000

def Valid (D : α → β → Prop) (R : Set (α × β)) :=
  Set.InjOn Prod.fst R ∧ Set.InjOn Prod.snd R ∧ ∀ p ∈ R, D p.1 p.2

def Extends (D : α → β → Prop) :=
  ∃ f, RowMap P Q A (e '' A) f ∧ Set.EqOn f e A ∧ ∀ x ∈ P.gen A, D x (f x)

variable {P Q e A} {D : α → β → Prop}

theorem contained {f : α → β} (m : RowMap P Q A (e '' A) f) (t : Set.EqOn f e A) :
    graph P Q e A ⊆ {z | z.1 ∈ P.gen A ∧ f z.1 = z.2} := by
  apply (pair P Q).gen_le
  · intro x y h k
    change P.mul x.1 y.1 ∈ P.gen A ∧ f (P.mul x.1 y.1) = Q.mul x.2 y.2
    exact ⟨P.gen_closed _ h.1 k.1,by rw [m.prod _ h.1 _ k.1,h.2,k.2]⟩
  rintro _ ⟨x,h,rfl⟩
  exact ⟨P.seed _ h,t h⟩

theorem necessary (h : Extends P Q e A D) : Valid D (graph P Q e A) := by
  obtain ⟨f,m,t,c⟩ := h
  have u := contained m t
  refine ⟨fun x hx y hy eq => Prod.ext eq ?_,fun x hx y hy eq => Prod.ext ?_ eq,?_⟩
  · exact (u hx).2.symm.trans ((congrArg f eq).trans (u hy).2)
  · exact m.bij.injOn (u hx).1 (u hy).1 ((u hx).2.trans (eq.trans (u hy).2.symm))
  intro z p
  exact (u p).2 ▸ c z.1 (u p).1

end QIso.RowGraph

