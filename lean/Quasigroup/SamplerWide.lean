import Quasigroup.SamplerTranslate
import Mathlib.Tactic.Abel

/-! If the events cover all small cosets, the successful points of one translate have small affine index. -/
set_option autoImplicit false
namespace QIso.Sampler
open Finset
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {xs : List X} {F : Finset (Finset X)} {A : Finset X} {b : ℕ}

def Covers (b : ℕ) (F : Finset (Finset X)) : Prop :=
  ∀ (H : AddSubgroup X) (a : X), 4*b*Nat.card H ≤ Fintype.card X →
    ∃ S ∈ F, ∀ x, x-a ∈ H → x ∈ S

def Wide (b : ℕ) (l : List X) : Prop :=
  ∀ (H : AddSubgroup X) (a : X), (∀ x ∈ l, x-a ∈ H) →
    Fintype.card X < 4*b*Nat.card H

theorem extract (hb : 0 < b) (full : ∀ x, x ∈ xs) (thin : Thin b F) (cover : Covers b F)
    (dense : Fintype.card X ≤ b*A.card) :
    ∃ (a : X) (l : List X), l ≠ [] ∧ Wide b l ∧
      (∀ x ∈ l, x ∈ A ∧ x ∈ shift a (sample b xs F)) := by
  let P := sample b xs F
  obtain ⟨a,ha⟩ := many xs F dense
  let l := (shift a P).filter fun x => decide (x ∈ A)
  have hl : ∀ x, x ∈ l ↔ x ∈ shift a P ∧ x ∈ A := by
    intro x
    simp only [l,List.mem_filter,decide_eq_true_eq]
  refine ⟨a,l,?_,?_,fun x hx => ((hl x).mp hx).symm⟩
  · intro he
    have hz : hits A (shift a P) = 0 := by
      rw [hits,List.countP_eq_length_filter]
      change l.length = 0
      rw [he,List.length_nil]
    have hp : 0 < 2*bits F.card := Nat.mul_pos (by decide) (Nat.succ_pos _)
    exact (hp.trans_le ha).ne' hz
  intro H u hH
  by_contra! e
  obtain ⟨S,hS,h⟩ := cover H (u-a) e
  apply (rare hb full thin hS).not_ge
  refine ha.trans (compare ?_)
  intro x hx hA
  apply h
  rw [show x-(u-a) = x+a-u by abel]
  exact hH _ ((hl _).mpr ⟨List.mem_map.mpr ⟨x,hx,rfl⟩,hA⟩)

end QIso.Sampler

