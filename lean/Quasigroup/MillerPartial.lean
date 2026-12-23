import Quasigroup.PartialTransport
import Quasigroup.StackCompact
import Quasigroup.Enumerate

/-! A finite partial injection, including its partial inverse. No enumeration of the ambient symmetric group is used to extend it. -/
set_option autoImplicit false
namespace QIso.Miller
open Finset Equiv Short Schreier Glue Soluble
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α] {P Q : Table α}
  {x y z : α} {f : Perm α} {n k b : ℕ}

structure Partial (α : Type u) where
  keys : Finset α
  imageAt : α → α
  back : α → α
  inverse : ∀ x ∈ keys, back (imageAt x) = x

namespace Partial
variable (s : Partial α)

def empty (α : Type u) : Partial α := ⟨∅,id,id,fun _ _ => rfl⟩

def used := s.keys.image s.imageAt

def put (hx : x ∉ s.keys) (hy : y ∉ s.used) : Partial α where
  keys := insert x s.keys
  imageAt := Function.update s.imageAt x y
  back := Function.update s.back y x
  inverse := by
    intro t e
    rcases mem_insert.mp e with rfl|i
    · rw [Function.update_self,Function.update_self]
    have d : t ≠ x := fun h => hx (h ▸ i)
    have v : s.imageAt t ≠ y := fun h => hy (mem_image.mpr ⟨_,i,h⟩)
    rw [Function.update_of_ne d,Function.update_of_ne v,s.inverse _ i]

def agrees (f : Perm α) := ∀ x ∈ s.keys, s.imageAt x = f x

omit [Fintype α]
theorem put_iff (hx : x ∉ s.keys) (hy : y ∉ s.used) (f : Perm α) :
    (s.put hx hy).agrees f ↔ s.agrees f ∧ f x = y := by
  change (∀ t ∈ insert x s.keys, Function.update s.imageAt x y t = f t) ↔ _
  constructor
  · intro h
    refine ⟨fun t i => ?_,?_⟩
    · have d : t ≠ x := fun e => hx (e ▸ i)
      simpa only [Function.update_of_ne d] using h _ (mem_insert_of_mem i)
    simpa using (h x (mem_insert_self _ _)).symm
  rintro ⟨h,e⟩ t i
  rcases mem_insert.mp i with rfl|m
  · rw [Function.update_self,e]
  rw [Function.update_of_ne (show t ≠ x from fun u => hx (u ▸ m)),h t m]

theorem free (hx : x ∉ s.keys) (h : s.agrees f) : f x ∉ s.used := by
  intro v
  obtain ⟨t,i,e⟩ := mem_image.mp v
  exact hx (f.injective ((h t i).symm.trans e) ▸ i)

end Partial

end QIso.Miller

