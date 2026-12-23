import Quasigroup.CarryCap

/-! A subgroup of the product of a point group and the retained auxiliary groups, projecting onto every allowed point motion. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Carry
open Finset Equiv Geometry Follow Factors
universe u v w t
variable {α G Γ Λ : Type u} [Group G] [Group Γ] [Group Λ]
  [Fintype α] {P Q : Table α} {H H' : Stage P} {K K' : Stage Q}
  {m n z k : ℕ} {b : ℝ} {A B : Subgroup (Perm α)}
variable {U : Type u} [Group U]

structure Cover (G Γ : Type u) [Group G] [Group Γ] where
  joint : Subgroup (G × Γ)
  full : ∀ g, ∃ x, (g,x) ∈ joint

namespace Cover
variable (d : Cover G Γ) (π : U →* G) (e : Cover U Λ)

def silent : Subgroup G := d.joint.comap (MonoidHom.inl G Γ)

def pull : Cover U Γ where
  joint := d.joint.comap (π.prodMap (MonoidHom.id Γ))
  full g := d.full (π g)

def adjoin : Cover U (Γ × Λ) where
  joint := d.joint.comap (π.prodMap (MonoidHom.fst Γ Λ)) ⊓
    e.joint.comap ((MonoidHom.id U).prodMap (MonoidHom.snd Γ Λ))
  full g := by
    obtain ⟨x,hx⟩ := d.full (π g)
    obtain ⟨y,hy⟩ := e.full g
    exact ⟨(x,y),hx,hy⟩

theorem pull_eq : (d.pull π).silent = d.silent.comap π := rfl

theorem adjoin_eq :
    (d.adjoin π e).silent = d.silent.comap π ⊓ e.silent := rfl

def point : d.joint →* G := (MonoidHom.fst G Γ).comp d.joint.subtype
def matrices : d.joint →* Γ := (MonoidHom.snd G Γ).comp d.joint.subtype

theorem onto : Function.Surjective d.point := by
  intro x
  obtain ⟨t,h⟩ := d.full x
  exact ⟨⟨(x,t),h⟩,rfl⟩

theorem matrix_trivial (x : d.matrices.ker) : x.val.val.2 = 1 := x.property

def into : d.matrices.ker →* d.silent :=
  (d.point.comp d.matrices.ker.subtype).codRestrict _ fun x => by
    change (x.val.val.1,(1:Γ)) ∈ d.joint
    rw [← d.matrix_trivial x]
    exact x.val.property

theorem faithful : Function.Injective d.into := by
  intro x y h
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
  · exact congrArg Subtype.val h
  exact (d.matrix_trivial x).trans (d.matrix_trivial y).symm

theorem kernel (h : Cap d.silent b) : Cap d.matrices.ker b :=
  h.restrict d.into d.faithful

end Cover

end QIso.Carry

