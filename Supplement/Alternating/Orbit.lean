import Supplement.Alternating.Lift

/-!
# Oriented copies of a seven-letter block

The conjugate of the odd-order element depends only on the images
of its seven labels. The inverter need not enjoy this property.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Alternating.Block
open Equiv Perm Finset Subgroup
universe v
variable {G I D : Type v} [Group G] [Fintype I] [Field D]
  {σ : G →* Perm I} (B : Block σ D)

def letters (g : G) : Finset I := B.A.image (σ g)
def elt (g : G) := MulAut.conj g B.x
def flip (g : G) := MulAut.conj g B.y

theorem card (g : G) : (B.letters g).card = 7 := by
  rw [letters,card_image_of_injective _ (σ g).injective,B.size]

theorem left (g a : G) : B.elt (g*a) = MulAut.conj g (B.elt a) := by
  rw [elt,map_mul]
  rfl

theorem moved (g a : G) : B.letters (g*a) = (B.letters a).image (σ g) := by
  rw [letters,letters,map_mul,image_image]
  rfl

theorem supported {x : G} (s : (σ x).support ⊆ B.A) (g : G) :
    (σ (MulAut.conj g x)).support ⊆ B.letters g := by
  rw [MulAut.conj_apply,map_mul,map_mul,map_inv,support_conj]
  intro i m
  obtain ⟨j,h,rfl⟩ := mem_map.mp m
  exact mem_image_of_mem _ (s h)

theorem nontrivial (g : G) : σ (B.elt g) ≠ 1 := by
  rw [elt,MulAut.conj_apply,map_mul,map_mul,map_inv]
  change MulAut.conj (σ g) (σ B.x) ≠ 1
  exact (map_ne_one_iff _ (MulAut.conj (σ g)).injective).mpr B.nonzero

theorem same {a b : G} (e : ∀ i ∈ B.A, σ a i = σ b i) : B.elt a = B.elt b := by
  have t := B.invariant (b⁻¹*a) (fun i m => by
    rw [map_mul,map_inv,Perm.mul_apply,e i m,Perm.inv_apply_self])
  apply (MulAut.conj b⁻¹).injective
  rw [←B.left,←B.left,inv_mul_cancel,elt,elt,t,map_one]
  rfl

theorem fixed {g a : G} (t : ∀ i ∈ B.letters a, σ g i = i) :
    MulAut.conj g (B.elt a) = B.elt a := by
  rw [←B.left]
  apply B.same
  intro i m
  rw [map_mul,Perm.mul_apply]
  exact t _ (mem_image_of_mem _ m)

theorem commute {g a : G} (d : _root_.Disjoint (B.letters a) (σ g).support) :
    B.elt a * g = g * B.elt a := by
  have c := B.fixed (g := g) (a := a) (fun i m =>
    notMem_support.mp (Finset.disjoint_left.mp d m))
  exact (mul_inv_eq_iff_eq_mul.mp c).symm

theorem position (h : Cover σ) (large : 84 ≤ Fintype.card I) {S : Finset I}
    (n : 7 ≤ S.card) : ∃ g, B.letters g ⊆ S := by
  have le : Fintype.card ↥B.A ≤ Fintype.card ↥S := by
    rw [Fintype.card_coe,Fintype.card_coe,B.size]
    exact n
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
  obtain ⟨g,e,_⟩ := h.matching (fun i : B.A => i.val) (fun i => (f i).val)
    Subtype.val_injective (Subtype.val_injective.comp f.injective)
    (by rw [Fintype.card_coe,B.size]; omega)
  refine ⟨g,fun i m => ?_⟩
  obtain ⟨z,hz,rfl⟩ := mem_image.mp m
  rw [show σ g z = (f ⟨z,hz⟩).val from e ⟨z,hz⟩]
  exact (f ⟨z,hz⟩).property

end QIso.Supplement.Alternating.Block
