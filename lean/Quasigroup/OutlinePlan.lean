import Quasigroup.OutlineActions
import Quasigroup.FibreOrderMap

/-! Assemble the old and name actions into the exact input format of the simultaneous comparison algorithm. -/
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
variable {D : Gate A.Root B.Root}

structure Plan (A : Profile P V) (B : Profile Q W) (D : Gate A.Root B.Root) where
  d : A.Names ≃ B.Names
  g : V ≃+ W
  m : Match A B d g
  b : A.Root ≃ B.Root
  old : b ∈ D.accepts

namespace Plan
variable (p : Plan A B D)

abbrev GroupOf := ↥(D.slope p.old) × ↥A.movers

def base : Family.Base A.part p.GroupOf where
  names := {
    ρ := (MonoidHom.fst _ _).comp (A.movers.subtype.comp (MonoidHom.snd _ _))
    zero := fun u => (show Match A A u.2.val.1 u.2.val.2 from u.2.property).zero }
  old := (D.slope p.old).subtype.comp (MonoidHom.fst _ _)

def linear : p.GroupOf →* Perm A.Root × AddAut V :=
  p.base.old.prod (A.linear.comp (MonoidHom.snd _ _))

theorem faithful : Function.Injective p.linear := by
  intro x y h
  have e := congrArg Prod.snd h
  have t := congrArg Prod.fst h
  exact Prod.ext (Subtype.ext t) (A.injective e)

def origin : α ≃ β := FibreOrder.lift p.m p.b

theorem names (x : α) : p.d (A.name x) = B.name (p.origin x) :=
  FibreOrder.names p.m p.b x

theorem roots (x : A.Root) : p.origin x.val = (p.b x).val :=
  FibreOrder.roots p.m p.b x

end Plan

end QIso.Outline

