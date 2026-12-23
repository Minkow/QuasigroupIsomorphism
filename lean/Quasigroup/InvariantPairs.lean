import Quasigroup.GrowFinite
import Quasigroup.OrbitList
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Group.Action.Basic

/-! Invariant equivalence relations on a finite part of the ambient
action. New pairs arise by symmetry, transitivity and generator images. -/
set_option autoImplicit false
namespace QIso.Soluble
open Short Schreier Finset
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]

def Invariant (S : List G) (D : Finset X) :=
  ∀ g ∈ groupOf S, ∀ x ∈ D, g • x ∈ D

structure Partition (S : List G) (D : Finset X) (R : Finset (X × X)) : Prop where
  sub : R ⊆ D ×ˢ D
  refl : ∀ x ∈ D, (x,x) ∈ R
  sym : ∀ {x y}, (x,y) ∈ R → (y,x) ∈ R
  trans : ∀ {x y z}, (x,y) ∈ R → (y,z) ∈ R → (x,z) ∈ R
  move : ∀ g ∈ groupOf S, ∀ {x y}, (x,y) ∈ R → (g • x,g • y) ∈ R

variable {S : List G} {D : Finset X} {R : Finset (X × X)}

theorem Partition.left (h : Partition S D R) {x y : X} (m : (x,y) ∈ R) :
    x ∈ D := (Finset.mem_product.mp (h.sub m)).1

theorem Partition.right (h : Partition S D R) {x y : X} (m : (x,y) ∈ R) :
    y ∈ D := (Finset.mem_product.mp (h.sub m)).2

variable [DecidableEq X] (S D R)

def expand :=
  (D ×ˢ D).filter fun t =>
    t ∈ R ∨ t.1 = t.2 ∨ (t.2,t.1) ∈ R ∨ (∃ z ∈ D, (t.1,z) ∈ R ∧ (z,t.2) ∈ R) ∨
      (letters S).any (fun g => decide ((g⁻¹ • t.1,g⁻¹ • t.2) ∈ R)) = true

theorem expands (x y : X) :
    (x,y) ∈ expand S D R ↔ (x ∈ D ∧ y ∈ D) ∧
      ((x,y) ∈ R ∨ x = y ∨ (y,x) ∈ R ∨ (∃ z ∈ D, (x,z) ∈ R ∧ (z,y) ∈ R) ∨
      ∃ g ∈ letters S, (g⁻¹ • x,g⁻¹ • y) ∈ R) := by
  simp only [expand,mem_filter,mem_product,List.any_eq_true,decide_eq_true_eq]

theorem includes (sub : R ⊆ D ×ˢ D) : R ⊆ expand S D R := by
  rintro ⟨x,y⟩ h
  exact (expands S D R x y).mpr ⟨mem_product.mp (sub h),.inl h⟩

theorem stays {W : Finset (X × X)} (part : Partition S D W) (h : R ⊆ W) :
    expand S D R ⊆ W := by
  rintro ⟨x,y⟩ a
  obtain ⟨⟨hx,_⟩,e⟩ := (expands _ _ _ _ _).mp a
  rcases e with m|rfl|m|⟨z,_,b,c⟩|⟨g,hg,s⟩
  · exact h m
  · exact part.refl x hx
  · exact part.sym (h m)
  · exact part.trans (h b) (h c)
  simpa only [smul_inv_smul] using part.move g (letters_mem hg) (h s)

end QIso.Soluble
