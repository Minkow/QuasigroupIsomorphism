import Quasigroup.LocatedEmbedding

/-! Every ambient orbit meeting a located subtable lies inside it. Paths using the common known subtable can be read back at every intermediate point. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
  [Fintype α] [Fintype β] [Fintype γ]
  {P : Table α} {Q : Table β} {R : Table γ}
  {H : Stage P} {K : Stage Q} {M : Stage R}

namespace Inclusion
variable (J : Inclusion H K)

omit [Fintype α] in
theorem invariant {a b : β} (t : K.relation a b) :
    a ∈ Set.range J.i ↔ b ∈ Set.range J.i := by
  have r : Set.range J.i = J.i '' Set.univ := Set.image_univ.symm
  rw [r]
  exact Q.reach_inside (J.old.ge.trans (Set.image_mono (Set.subset_univ _)))
    (J.closed (fun _ _ _ _ => trivial)) t

omit [Fintype α] in
theorem backAux {a b : β} (t : Q.Reach ↑K.S a b) :
    ∀ x y, J.i x = a → J.i y = b → P.Reach ↑H.S x y := by
  induction t with
  | refl =>
    intro x y m u
    rw [J.i.injective (m.trans u.symm)]
    exact .refl _
  | @left a e b =>
    intro x y m u
    obtain ⟨z,h,rfl⟩ := J.covers a e
    subst b
    rw [← J.prod] at u
    rw [J.i.injective u]
    exact .left h _
  | @right a e b =>
    intro x y m u
    obtain ⟨z,h,rfl⟩ := J.covers a e
    subst b
    rw [← J.prod] at u
    rw [J.i.injective u]
    exact .right h _
  | symm _ ih => exact fun x y a b => (ih y x b a).symm
  | trans u _ f g =>
    intro x y m t
    obtain ⟨z,e⟩ := (J.invariant u).mp ⟨x,m⟩
    exact (f x z m e).trans (g z y e t)

omit [Fintype α] in
theorem back {x y : α} (v : K.relation (J.i x) (J.i y)) : H.relation x y :=
  J.backAux v x y rfl rfl

def name : H.Orbits → K.Orbits := Quotient.map J.i (fun _ _ t => J.forward t)

omit [Fintype α] [Fintype β] in
theorem at_name (x : α) : J.name (H.index x) = K.index (J.i x) := rfl

omit [Fintype α] in
theorem name_injective : Function.Injective J.name := by
  intro x y n
  obtain ⟨a,rfl⟩ := H.onto x
  obtain ⟨b,rfl⟩ := H.onto y
  exact H.same.mpr (J.back (K.same.mp n))

omit [Fintype α] in
theorem root : J.name H.root = K.root :=
  (K.root_iff _).mpr (J.from_old H.present.choose_spec)

omit [Fintype α] in
theorem lift {i : H.Orbits} {x : β} (e : J.name i = K.index x) :
    ∃ y, J.i y = x ∧ H.index y = i := by
  obtain ⟨a,rfl⟩ := H.onto i
  obtain ⟨y,rfl⟩ := (J.invariant (K.same.mp e)).mp ⟨a,rfl⟩
  exact ⟨y,rfl,J.name_injective e.symm⟩

end Inclusion

end QIso.Geometry

