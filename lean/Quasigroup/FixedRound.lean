import Quasigroup.UpdateBound

/-! Termination counts entries, with repetitions used to encode all
nonempty parameter sets. The update function need not be monotone in
the old table. It is enough that it retain old entries. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Updates
open Finset
universe v
variable {X : Type v} [DecidableEq X] [Fintype X] {A : Finset X} {C s : ℕ}
    {F : Rows X} {U : Updates X}

def indices (X : Type v) [DecidableEq X] [Fintype X] (s : ℕ) :=
  univ.filter fun S : Finset X => S.card ≤ s

omit [Fintype X] in
theorem padded {S : Finset X} (ne : S.Nonempty) (small : S.card ≤ s) :
    ∃ f : Fin s → X, univ.image f = S := by
  obtain ⟨a,ha⟩ := ne
  haveI : Nonempty (↥S) := ⟨⟨a,ha⟩⟩
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le (α := ↥S) (β := Fin s) (by simpa)
  let p := Function.invFun i
  have rev : Function.LeftInverse p i := Function.leftInverse_invFun i.injective
  refine ⟨fun j => (p j).val,Subset.antisymm (image_subset_iff.mpr (fun j _ => (p j).property)) ?_⟩
  intro x hx
  exact mem_image.mpr ⟨i ⟨x,hx⟩,mem_univ _,congrArg Subtype.val (rev ⟨x,hx⟩)⟩

theorem index_count (X : Type v) [DecidableEq X] [Fintype X] (s : ℕ)
    (h : 2 ≤ Fintype.card X) : (indices X s).card ≤ Fintype.card X^(s+1) := by
  let B := univ.image (fun f : Fin s → X => univ.image f)
  have le : indices X s ⊆ insert ∅ B := by
    intro S hs
    rcases S.eq_empty_or_nonempty with e|ne
    · exact mem_insert.mpr (Or.inl e)
    obtain ⟨f,hf⟩ := padded ne (mem_filter.mp hs).2
    exact mem_insert_of_mem (mem_image.mpr ⟨f,mem_univ _,hf⟩)
  apply (card_le_card le).trans
  have b : B.card ≤ Fintype.card X^s := card_image_le.trans (by simp)
  have pos := Nat.one_le_pow s (Fintype.card X) (by omega)
  rw [pow_succ]
  have := Nat.mul_le_mul_left (Fintype.card X^s) h
  have := card_insert_le ∅ B
  omega

def cells (s : ℕ) (F : Rows X) := ∑ S ∈ indices X s, (F S).card

theorem cell_bound (h : 2 ≤ Fintype.card X) (s : ℕ) (F : Rows X) :
    cells s F ≤ Fintype.card X^(s+2) := by
  have he := sum_le_sum (s := indices X s)
    (fun S _ => card_le_univ (F S))
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at he
  rw [pow_succ _ (s+1)]
  exact he.trans (Nat.mul_le_mul_right _ (index_count X s h))

theorem strict_step (ne : U.next A C s F ≠ F) :
    cells s F < cells s (U.next A C s F) := by
  apply sum_lt_sum (fun S _ => card_le_card (U.grow A C s F S))
  have he : ∃ S, U.next A C s F S ≠ F S := by
    by_contra! e
    exact ne (funext e)
  obtain ⟨S,e⟩ := he
  have size : S.card ≤ s := by
    by_contra big
    exact e (if_neg big)
  exact ⟨S,mem_filter.mpr ⟨mem_univ _,size⟩,
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨U.grow A C s F S,Ne.symm e⟩)⟩

theorem termination (U : Updates X) (A : Finset X) (C s : ℕ) (h : 2 ≤ Fintype.card X) :
    ∃ i ≤ Fintype.card X^(s+2), U.next A C s (U.run A C s i) = U.run A C s i := by
  by_contra! bad
  have le (i : ℕ) (hi : i ≤ Fintype.card X^(s+2)+1) :
      i ≤ cells s (U.run A C s i) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      rw [step]
      exact (ih (by omega)).trans_lt (strict_step (bad i (by omega)))
  exact (Nat.lt_irrefl _ ((le _ le_rfl).trans (cell_bound h s _)))

theorem bounded_fixed (hc : 10 ≤ C) (hs : 3 ≤ s) (hm : (C*s)^(100*s) ≤ A.card)
    (thirds : ∀ x y, (U.thirds x y).card ≤ 3*C)
    (test : ∀ t < Fintype.card X^(s+2), U.tested A C s (U.run A C s t)) :
    ∃ (i : ℕ) (_ : i ≤ Fintype.card X^(s+2))
      (e : U.next A C s (U.run A C s i) = U.run A C s i), (stable e).Bounded C := by
  have hn : 2 ≤ Fintype.card X := by
    have c : C ≤ C*s := Nat.le_mul_of_pos_right _ (by omega)
    exact ((show 2 ≤ C*s by omega).trans ((Nat.le_pow (by omega)).trans hm)).trans
      (card_le_univ _)
  obtain ⟨i,hi,e⟩ := U.termination A C s hn
  exact ⟨i,hi,e,stages hc hs hm thirds (fun j hj => test _ (hj.trans_le hi))⟩

end QIso.Geometry.Updates
