import Supplement.Alternating.Orbit

/-!
# Transporting ordered pairs of disjoint blocks
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Alternating.Block
open Equiv Finset
universe v
variable {G I D : Type v} [Group G] [Fintype I] [Field D]
  {σ : G →* Perm I} (B : Block σ D)

def label (g : G) (x : B.A) := σ g x.val

theorem label_inj (g : G) : Function.Injective (B.label g) :=
  (σ g).injective.comp Subtype.val_injective

theorem joint {a b : G} (d : Disjoint (B.letters a) (B.letters b)) :
    Function.Injective (Sum.elim (B.label a) (B.label b)) := by
  apply (B.label_inj a).sumElim (B.label_inj b)
  intro i j e
  have m : B.label a i ∈ B.letters a := mem_image_of_mem _ i.property
  rw [e] at m
  exact Finset.disjoint_left.mp d m (mem_image_of_mem _ j.property)

theorem transport (h : Cover σ) (large : 84 ≤ Fintype.card I) {a b c d : G}
    (s : Disjoint (B.letters a) (B.letters b)) (t : Disjoint (B.letters c) (B.letters d)) :
    ∃ g : G, MulAut.conj g (B.elt a) = B.elt c ∧ MulAut.conj g (B.elt b) = B.elt d := by
  obtain ⟨g,m,_⟩ := h.matching _ _ (B.joint s) (B.joint t)
    (by rw [Fintype.card_sum,Fintype.card_coe,B.size]; omega)
  refine ⟨g,?_,?_⟩
  · rw [←B.left]
    apply B.same
    intro i u
    rw [map_mul,Perm.mul_apply]
    exact m (.inl ⟨i,u⟩)
  rw [←B.left]
  apply B.same
  intro i u
  rw [map_mul,Perm.mul_apply]
  exact m (.inr ⟨i,u⟩)

theorem many (h : Cover σ) (large : 84 ≤ Fintype.card I) {r : ℕ}
    (room : 7*r+2 ≤ Fintype.card I) :
    ∃ g : Fin r → G, ∀ i j, i ≠ j → Disjoint (B.letters (g i)) (B.letters (g j)) := by
  obtain ⟨e⟩ : Nonempty ((Fin r × Fin 7) ↪ I) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mul_comm]; omega)
  let f (i : Fin r) (j : Fin 7) := e (i,j)
  let T (i : Fin r) := univ.image (f i)
  have size (i : Fin r) : 7 ≤ (T i).card := by
    have a : Function.Injective (f i) := fun _ _ u => congrArg Prod.snd (e.injective u)
    rw [show T i = univ.image (f i) from rfl,card_image_of_injective _ a,card_univ,Fintype.card_fin]
  choose g m using fun i => B.position h large (size i)
  refine ⟨g,fun i j ne => (Disjoint.mono (m i) (m j)) ?_⟩
  apply Finset.disjoint_left.mpr
  intro x p q
  obtain ⟨a,_,rfl⟩ := mem_image.mp p
  obtain ⟨b,_,w⟩ := mem_image.mp q
  exact ne (congrArg Prod.fst (e.injective w.symm))

end QIso.Supplement.Alternating.Block
