import Quasigroup.OutlineActual

/-! Cardinalities, flags, ties, token incidence and the three relations on names are all forced by any point solution. -/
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
namespace Actual
variable (u : Actual A B e g)

def fibre (i : A.Names) : A.Fibre i ≃ B.Fibre (u.names i) :=
  e.subtypeEquiv fun x => by
    change A.name x = i ↔ B.name (e x) = u.names i
    rw [← u.names_eq,u.names.injective.eq_iff]

theorem carries_edge (op : Slot) (i j k : A.Names) :
    A.edge op i j k ↔ B.edge op (u.names i) (u.names j) (u.names k) := by
  constructor
  · rintro ⟨x,y,rfl,rfl,rfl⟩
    exact ⟨e x,e y,rfl,rfl,(congrArg B.name (Slot.equivariant u.prod op x y)).symm⟩
  rintro ⟨x,y,v,w,t⟩
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨b,rfl⟩ := e.surjective y
  exact ⟨a,b,u.names.injective v,u.names.injective w,
    u.names.injective ((congrArg B.name (Slot.equivariant u.prod op a b)).trans t)⟩

theorem passes : Match A B u.names g := by
  refine ⟨?_,fun i => Nat.card_congr (u.fibre i),u.flag,u.tie,?_,u.carries_edge⟩
  · exact (B.name_zero _).mpr ((u.base A.H.present.choose).mp A.H.present.choose_spec)
  intro i a
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective i
  exact (A.token_iff x a).trans ((u.pos x a).trans (B.token_iff (e x) (g a)).symm)

end Actual

end QIso.Outline

