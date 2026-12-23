import Quasigroup.OutlinePlan

/-! A comparison against the padded origin is equivalent to the original joint constraints, in both directions. Only the final comparison requires preservation of multiplication. -/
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

def Good (A : Profile P V) (B : Profile Q W) (D : Gate A.Root B.Root) (e : α ≃ β) :=
  ∃ (g : V ≃+ W) (u : Actual A B e g), u.roots ∈ D.accepts

theorem Good.planned (h : Good A B D e) : Nonempty (Plan A B D) := by
  obtain ⟨g,u,k⟩ := h
  exact ⟨u.names,g,u.passes,u.roots,k⟩

namespace Plan
variable (p : Plan A B D) {f : Perm α}

theorem obtain_good (x : p.GroupOf) (h : p.base.Compatible x f)
    (iso : P.Iso Q (f.trans p.origin)) : Good A B D (f.trans p.origin) := by
  have u := (show Match A A x.2.val.1 x.2.val.2 from x.2.property).trans p.m
  have t : ∀ y, (x.2.val.1.trans p.d) (A.name y) = B.name ((f.trans p.origin) y) := by
    intro y
    exact (congrArg p.d (h.move y).symm).trans (p.names _)
  let z := u.realize t iso
  have eq : z.roots = x.1.val.trans p.b := by
    ext y
    change p.origin (f y.val) = (p.b (x.1.val y)).val
    exact (congrArg p.origin (h.const y)).trans (p.roots _)
  exact ⟨_,z,eq.symm ▸ x.1.property⟩

theorem restrict_good (h : Good A B D (f.trans p.origin)) :
    (∃ x, p.base.Compatible x f) ∧ P.Iso Q (f.trans p.origin) := by
  obtain ⟨t,z,u⟩ := h
  let a : D.slope p.old := ⟨z.roots.trans p.b.symm,D.quotient p.old u⟩
  let r : A.movers := ⟨(z.names.trans p.d.symm,t.trans p.g.symm),z.passes.trans p.m.symm⟩
  refine ⟨⟨(a,r),?_,?_⟩,z.prod⟩
  · intro y
    change A.name (f y) = p.d.symm (B.name (p.origin (f y)))
    exact (p.d.symm_apply_eq.mpr (p.names (f y)).symm).symm
  intro y
  change f y.val = (p.b.symm (z.roots y)).val
  apply p.origin.injective
  rw [p.roots,apply_symm_apply]
  rfl

theorem exact (f : Perm α) :
    (∃ x, p.base.Compatible x f) ∧ P.Iso Q (f.trans p.origin) ↔
      Good A B D (f.trans p.origin) := by
  exact ⟨by rintro ⟨⟨x,v⟩,w⟩; exact p.obtain_good x v w,p.restrict_good⟩

end Plan

end QIso.Outline

