import Quasigroup.BatchMap

/-! The return direction in §7 can be read from the committed rows
on three batches. Colors are local whenever their arity fits the list. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue
open Finset
universe u v w t a b c
variable {α : Type u} {β : Type v} {γ : Type w} {ι : Type t} {κ : Type a}
    {P : Table α} {Q : Table β} {R : Table γ}
variable {σ : Type b} {τ : Type c} {arity : σ → ℕ} {a : ℕ}

abbrev Paint (α : Type u) (arity : σ → ℕ) (τ : Type c) :=
  ∀ i : σ, (Fin (arity i) → α) → τ

def Respects (c : Paint α arity τ) (d : Paint β arity τ) (f : α → β) (X : Set α) :=
  ∀ i, ∀ x : Fin (arity i) → α, (∀ j, x j ∈ X) → c i x = d i (f ∘ x)

def Global (P : Table α) (Q : Table β) (c : Paint α arity τ) (d : Paint β arity τ)
    (e : α ≃ β) := P.Iso Q e ∧ Respects c d e Set.univ

def Test (P : Table α) (Q : Table β) (c : Paint α arity τ) (d : Paint β arity τ)
    (e : α ≃ β) (X : Set α) :=
  ∃ f : α → β, RowMap P Q X (e '' X) f ∧ Set.EqOn f e X ∧ Respects c d f (P.gen X)

structure Batches (α : Type u) (ι : Type t) where
  base : Set α
  label : α → ι
  outside : Finset ι
  covers : ∀ x, x ∈ base ∨ label x ∈ outside

namespace Batches
variable (B : Batches α ι)

abbrev onList (J : Finset ι) := scope B.base B.label J

def lists (a : ℕ) (P : Table α) (Q : Table β) (c : Paint α arity τ) (d : Paint β arity τ)
    (e : α ≃ β) :=
  ∀ J : Finset ι, J ⊆ B.outside → J.card ≤ a → Test P Q c d e (B.onList J)

theorem covers_tuple {n : ℕ} (x : Fin n → α) :
    ∃ J : Finset ι, J ⊆ B.outside ∧ J.card ≤ n ∧ ∀ j, x j ∈ B.onList J := by
  let T := univ.image (B.label ∘ x)
  refine ⟨T ∩ B.outside,inter_subset_right,?_,?_⟩
  · exact (card_le_card inter_subset_left).trans (card_image_le.trans_eq (by simp))
  intro j
  exact Or.imp_right (fun h => mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ j),h⟩) (B.covers _)

variable {B} {c : Paint α arity τ} {d : Paint β arity τ} {e : α ≃ β}

theorem localize (B : Batches α ι) (a : ℕ) (h : Global P Q c d e) : B.lists a P Q c d e :=
  fun _ _ _ => ⟨e,global_row h.1 _,Set.eqOn_refl _ _,fun i x _ => h.2 i x (fun _ => trivial)⟩

theorem product (h : B.lists a P Q c d e) (enough : 3 ≤ a) : P.Iso Q e := by
  intro x y
  let v : Fin 3 → α := fun i => if i.val = 0 then x else if i.val = 1 then y else P.mul x y
  obtain ⟨J,sub,sz,mem⟩ := B.covers_tuple v
  obtain ⟨f,t,g,_⟩ := h J sub (sz.trans enough)
  have a1 : x ∈ B.onList J := mem 0
  have a2 : y ∈ B.onList J := mem 1
  have a3 : P.mul x y ∈ B.onList J := mem 2
  rw [← g a3,← g a1,← g a2]
  exact t.prod x (P.seed _ a1) y (P.seed _ a2)

theorem colors (h : B.lists a P Q c d e) (i : σ) (enough : arity i ≤ a)
    (x : Fin (arity i) → α) : c i x = d i (e ∘ x) := by
  obtain ⟨J,sub,sz,mem⟩ := B.covers_tuple x
  obtain ⟨f,_,g,q⟩ := h J sub (sz.trans enough)
  exact (q i x (fun j => P.seed _ (mem j))).trans
    (congrArg (d i) (funext fun j => g (mem j)))

theorem exact (enough : 3 ≤ a) (short : ∀ i, arity i ≤ a) :
    B.lists a P Q c d e ↔ Global P Q c d e :=
  ⟨fun h => ⟨product h enough,fun i x _ => colors h i (short i) x⟩,localize B a⟩

end Batches
end QIso.Glue
