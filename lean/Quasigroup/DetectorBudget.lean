import Quasigroup.RowBudget

/-! Bounds for the actual domains, before calling the position or
cocycle algorithms. The row-action degree and the number of roots
are deliberately counted separately. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue
open Finset Module Gluing
universe u v w
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {a h z n : ℕ}

namespace RowCost
open Active
variable {E : V.Names → Type v} [∀ i, AddCommGroup (E i)] [∀ i, Finite (E i)]
    {p : ℕ} [Fact p.Prime] [∀ i, Module (ZMod p) (E i)]
    (L : V.Equations (limit z) (ZMod p) E)

include p in
theorem field_bound [Nontrivial (Space E)] (bound : ∀ i, Nat.card (E i) ≤ n^per z) :
    p ≤ n^per z := by
  obtain ⟨x,hx⟩ := exists_ne (0 : Space E)
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have c := Nat.card_le_card_of_injective _ (smul_left_injective (ZMod p) hi)
  rw [Nat.card_eq_fintype_card (α := ZMod p),ZMod.card] at c
  exact c.trans (bound i)

structure Size (n : ℕ) : Prop where
  roots : {S : Finset V.Names | S.card ≤ 8*limit z}.ncard ≤ n^(80*z^2)
  atoms : Nat.card (Single.Atoms L.D) ≤ n^(16*z^8)
  lambda : (sparse (ZMod p) L.D (listExp z)).ncard ≤ n^(768*z^10)
  values : ∀ R : Finset V.Names, R.card ≤ 8*limit z →
    (root (ZMod p) E R).ncard ≤ n^(40*z^8)
  positions : ∀ R : Finset V.Names, Nat.card (Laws.Window L R (limit z)) ≤ n^(769*z^10)

theorem sizes [Nontrivial (Space E)] (base : Fintype.card α ≤ n) (hn : 2 ≤ n) (hz : 1 ≤ z)
    (bound : ∀ i, Nat.card (E i) ≤ n^per z) : Size L n := by
  have pn : 0 < n := by omega
  have cap : ∀ j : V.Strip (limit z), j.val.card ≤ limit z := fun j => j.property.2
  refine ⟨roots V base hn hz,?_,?_,?_,?_⟩
  · exact (Laws.degree (L := L) (limit z) cap pn bound).trans ((atoms V base hn).trans
      (Nat.pow_le_pow_right pn (le_trans (Nat.le_succ _) (degree hz))))
  · exact (L.lambda_size cap pn bound).trans (lambda V base hn hz)
  · intro R h
    exact (roots_bound R h pn bound).trans (Nat.pow_le_pow_right pn (root_size hz))
  intro R
  rw [Laws.positions]
  refine (Nat.mul_le_mul ((L.listed_size cap pn bound R).trans (lambda V base hn hz))
    (field_bound (p := p) bound)).trans ?_
  rw [← pow_add]
  have e : per z ≤ z^10 := Nat.pow_le_pow_right hz (by decide : 6 ≤ 10)
  exact Nat.pow_le_pow_right pn (by omega)

end RowCost
end QIso.Glue
