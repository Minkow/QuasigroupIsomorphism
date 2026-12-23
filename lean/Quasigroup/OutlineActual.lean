import Quasigroup.OutlineAssemble

/-! A true table comparison induces an old-table map and a preliminary match. No equivariance of a chosen bijection within each new fibre is required. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Outline
open Geometry Glue Finset Equiv
universe u v w t
variable {α β γ V W Y : Type u} [Fintype α] [Fintype β] [Fintype γ]
  {P : Table α} {Q : Table β} {R : Table γ}
variable [Add V] [Add W] [Add Y] {A : Profile P V} {B : Profile Q W} {C : Profile R Y}
  {d : A.Names ≃ B.Names} {g : V ≃+ W}
variable {e : α ≃ β} {b : A.Root ≃ B.Root}

structure Actual (A : Profile P V) (B : Profile Q W) (e : α ≃ β) (g : V ≃+ W) : Prop where
  prod : P.Iso Q e
  base : ∀ x, x ∈ A.H.S ↔ e x ∈ B.H.S
  flag : ∀ a, A.flag a ↔ B.flag (g a)
  tie : ∀ a b, A.tie a b ↔ B.tie (g a) (g b)
  pos : ∀ x a, a ∈ A.pos x ↔ g a ∈ B.pos (e x)

theorem Match.realize (m : Match A B d g) (h : ∀ x, d (A.name x) = B.name (e x))
    (q : P.Iso Q e) : Actual A B e g :=
  ⟨q,fun x => m.membership (h x),m.flag,m.tie,fun x => m.positions (h x)⟩

namespace Actual
variable (u : Actual A B e g)

include u in
omit [Fintype α] [Fintype β] in
theorem throughout : Transport P Q ↑A.H.S ↑B.H.S A.E B.E e := by
  refine ⟨u.prod,u.base,?_⟩
  intro x y
  rw [A.colors,B.colors,u.base,u.base]
  refine and_congr_right fun _ => ?_
  rw [Set.ext_iff,Set.ext_iff]
  constructor
  · intro p a
    obtain ⟨r,rfl⟩ := g.surjective a
    rw [← u.pos,← u.pos,p r]
  intro p a
  rw [u.pos,u.pos,p (g a)]

def names : A.Names ≃ B.Names := u.throughout.done.action

def roots : A.Root ≃ B.Root :=
  e.subtypeEquiv (fun x => (A.name_zero x).trans ((u.base x).trans (B.name_zero (e x)).symm))

theorem names_eq (x : α) : u.names (A.name x) = B.name (e x) := rfl

theorem roots_eq (x : A.Root) : e x.val = (u.roots x).val := rfl

end Actual

end QIso.Outline

