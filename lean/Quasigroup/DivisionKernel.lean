import Quasigroup.DivisionCharge
import Quasigroup.RecordGoals
import Quasigroup.SmallIntersection

/-! A membership test for pointwise fixation of all blocks.
The kernel is computed from generators by the bounded orbit tour. -/
set_option autoImplicit false
namespace QIso.Soluble
open Short Schreier Finset
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
variable [DecidableEq X] {S : List G} {D : Finset X} {R : Finset (X × X)}

def fixes (D : Finset X) (R : Finset (X × X)) (g : G) :=
  decide (∀ x ∈ D, (x,g • x) ∈ R)

namespace Division
variable (p : Division S D R)
include p

def whole : Subgroup G where
  carrier := {g | ∀ x ∈ D, (x,g • x) ∈ R}
  one_mem' := fun x m => by rw [one_smul]; exact p.refl x m
  mul_mem' := by
    intro g h a b x m
    rw [mul_smul]
    exact p.trans (b x m) (a _ (p.right (b x m)))
  inv_mem' := by
    intro g a x m
    have h := Records.onto D D (g := g) rfl (fun x h => p.right (a x h))
    have q := a _ ((h (g⁻¹ • x)).mpr (by rw [smul_inv_smul]; exact m))
    rw [smul_inv_smul] at q
    exact p.sym q

theorem test (g : G) : fixes D R g = true ↔ g ∈ p.whole := decide_eq_true_iff

theorem on_block {g : G} (h : g ∈ p.whole) (B : Label D R) :
    ∀ x ∈ B.val, g • x ∈ B.val := by
  obtain ⟨z,rfl⟩ := represented B
  intro x m
  have q := p.belongs.mp m
  exact p.belongs.mpr (p.trans q (h _ (p.right q)))

theorem small : Small (groupOf S) p.whole (Nat.card p.action.range) := by
  classical
  let key (g : G) := if h : g ∈ groupOf S then p.action.rangeRestrict ⟨g,h⟩ else 1
  refine by_values key le_rfl ?_
  intro g hg t ht e
  simp only [key,dif_pos hg,dif_pos ht] at e
  apply (p.action_kernel (⟨t,ht⟩⁻¹ * ⟨g,hg⟩)).mp
  rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]
  exact congrArg Subtype.val e.symm

end Division

def representatives (S : List G) (D : Finset X) (R : Finset (X × X)) :=
  tour (fixes D R) S ((blocks D R).card^(blocks D R).card)

def generators (S : List G) (D : Finset X) (R : Finset (X × X)) :=
  raw (fixes D R) S (representatives S D R)

end QIso.Soluble
