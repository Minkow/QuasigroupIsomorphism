import Quasigroup.IsolationLift
import Mathlib.GroupTheory.Index

/-! One restricted projection. Only its own quotient is required to be onto. The small faithful action is the original one, before restriction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Isolation
open Subgroup Separation Cross
universe u v w z
variable {G : Type u} [Group G] {W : Type u} [Group W] {π : G →* W}
    {H U : Subgroup G} {p l a b : ℕ}

structure Projection (G W : Type u) [Group G] [Group W] where
  X : Type u
  [group : Group X]
  view : G →* X
  onto : Function.Surjective view
  cut : Subgroup X
  q : cut →* W
  full : Function.Surjective q

namespace Projection
attribute [instance] group
variable (B : Projection G W)

def domain := B.cut.comap B.view

def localMap : B.domain →* B.cut :=
  (B.view.comp B.domain.subtype).codRestrict B.cut (fun x => x.property)

theorem localMap_apply (x : B.domain) : (B.localMap x).val = B.view x.val := rfl

theorem local_sur : Function.Surjective B.localMap := by
  intro x
  obtain ⟨g,h⟩ := B.onto x
  have e : g ∈ B.domain := show B.view g ∈ B.cut from h.symm ▸ x.property
  exact ⟨⟨g,e⟩,Subtype.ext h⟩

def read : B.domain →* W := B.q.comp B.localMap

theorem read_sur : Function.Surjective B.read := B.full.comp B.local_sur

theorem cost : B.domain.index = B.cut.index := index_comap_of_surjective _ B.onto

theorem included : B.view.ker ≤ B.domain := ker_le_comap _ _

theorem read_one {x : B.domain} (z : B.view x = 1) : B.read x = 1 := by
  have h : B.localMap x = 1 := Subtype.ext z
  rw [read,MonoidHom.comp_apply,h,map_one]

def Visible (l a : ℕ) : Prop :=
  ∃ (M : Type u) (_ : AddCommGroup M) (_ : Finite M) (_ : Small M l a)
    (ρ : Rep B.X M), Function.Injective ρ

theorem Visible.silent {B : Projection G W} (v : B.Visible l a) (cop : Nat.Coprime p l)
    {D : Type u} [Group D] {Y : Subgroup D} (m : Avoids Y p a) (f : D →* G)
    {y : D} (t : y ∈ Y) : B.view (f y) = 1 := by
  obtain ⟨M,_,_,size,ρ,inj⟩ := v
  apply inj
  rw [map_one]
  exact m cop size (ρ.comp (B.view.comp f)) t

end Projection

end QIso.Isolation

