import Quasigroup.SweepBelow

/-! A bijection preserving equality of labels in both directions induces a bijection of the two actual image sets. It suffices to retain one preimage of each distinct label. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}
variable {α : Type t} {p : X → α} {q : Y → α} {e : X ≃ Y}

def Compatible (p : X → α) (q : Y → α) (e : X ≃ Y) :=
  ∀ x y, p x = p y ↔ q (e x) = q (e y)

def tag (p : X → α) (x : X) : Set.range p := ⟨p x,x,rfl⟩

def origin (x : Set.range p) := Classical.choose x.property

theorem value (x : Set.range p) : p (origin x) = x.val := Classical.choose_spec x.property

theorem tag_all (p : X → α) : Function.Surjective (tag p) :=
  fun y => ⟨origin y,Subtype.ext (value y)⟩

namespace Compatible
variable (h : Compatible p q e)

def function (p : X → α) (q : Y → α) (e : X ≃ Y) (x : Set.range p) :=
  tag q (e (origin x))

include h

theorem apply (x : X) : function p q e (tag p x) = tag q (e x) :=
  Subtype.ext ((h _ _).mp (value (tag p x)))

theorem bij : Function.Bijective (function p q e) := by
  constructor
  · intro x y t
    exact Subtype.ext ((value x).symm.trans (((h _ _).mpr (congrArg Subtype.val t)).trans
      (value y)))
  intro y
  obtain ⟨x,rfl⟩ := tag_all q y
  obtain ⟨z,rfl⟩ := e.surjective x
  exact ⟨_,h.apply z⟩

def descend := Equiv.ofBijective _ h.bij

theorem eval (x : X) : h.descend (tag p x) = tag q (e x) := h.apply x

end Compatible

end QIso.Sweep

