import Quasigroup.TestComposition

/-! Three operations on the actual point tests needed at entry. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Test
open Equiv
universe u v w t s
variable {α : Type u} {β : Type v} {γ : Type w} {σ : Type t} {τ : Type s}
    {P : Table α} {Q : Table β} {R : Table γ} {arity : σ → ℕ}
    {c : Paint α arity τ} {d : Paint β arity τ} {b : Paint γ arity τ}
    {e : α ≃ β} {g : β ≃ γ} {X : Set α}

theorem image (a : α ≃ β) (b : β ≃ γ) (X : Set α) :
    (a.trans b) '' X = b '' (a '' X) := by rw [Set.image_image]; rfl

theorem triple [Nonempty α] {p q r : α ≃ β} {Y : Set α}
    (eq : q '' Y = r '' X)
    (hp : Test P Q c d p Y) (hq : Test P Q c d q Y) (hr : Test P Q c d r X) :
    Test P Q c d ((r.trans q.symm).trans p) X := by
  have a := hq.symm
  rw [eq] at a
  apply (hr.trans a).trans
  rwa [image,← eq,q.symm_image_image]

theorem difference [Nonempty α] {f : Perm α} (h : Test P Q c d e X) (stable : f '' X = X) :
    Test P Q c d (f.trans e) X ↔ Test P P c c f X := by
  constructor
  · intro a
    have k : Test Q P d c e.symm ((f.trans e) '' X) := by
      rw [image,stable]
      exact h.symm
    exact (a.trans k).congr (fun z _ => e.symm_apply_apply (f z))
  intro k
  exact k.trans (by rwa [stable])

def fixing (P : Table α) (c : Paint α arity τ) (X : Set α) [Nonempty α] :
    Subgroup (Perm α) where
  carrier := {p | p '' X = X ∧ Test P P c c p X}
  one_mem' := ⟨Set.image_id _,localize (Global.refl _ _) X⟩
  mul_mem' := by
    rintro p q ⟨hp,tp⟩ ⟨hq,tq⟩
    change (q.trans p) '' X = X ∧ Test P P c c (q.trans p) X
    exact ⟨by rw [image,hq,hp],tq.trans (by rwa [hq])⟩
  inv_mem' := by
    rintro p ⟨hp,tp⟩
    have k := tp.symm
    exact ⟨by change p.symm '' X = X; simpa only [hp] using p.symm_image_image X,
      by rw [hp] at k; exact k⟩

end QIso.Glue.Test
