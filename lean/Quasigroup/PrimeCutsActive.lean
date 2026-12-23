import Quasigroup.PrimeCutsDefault

/-! Zero-dimensional inputs may name arbitrarily many primes. Drop them before charging the list of prime powers used by the translation computation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
variable {I : Type u} [Fintype I] (D : I → Input G)
variable (B : ∀ i, (D i).Answer l)

open Separation
variable {q : ℕ}

variable {d z L A : ℕ}

open Carry Wiring ExplicitPosition
variable {k h W : ℕ}

variable (P : Parameters c d z L A) (R : Space d z L A W)
  (E : ∀ i, (D i).Answer (rankCut d z))

abbrev Active := {i : I // 0 < (D i).d}
abbrev live (i : Active D) := D i.val

theorem active_volume : volume (live D) ≤ volume D := by
  have h : Function.Injective (Subtype.val : Active D → I) := Subtype.val_injective
  let f := fun i => (D i).p ^ (D i).d
  change (∏ i : Active D, f i.val) ≤ ∏ i, f i
  rw [←Finset.prod_image h.injOn]
  apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.subset_univ _)
  exact fun i _ _ => Nat.pow_pos (Fact.out : (D i).p.Prime).pos

omit [Fintype I] in
theorem inactive (i : I) (t : ¬ 0 < (D i).d) : (D i).view.ker = ⊤ := by
  have h : Nat.card (D i).V = 1 := by rw [(D i).size,Nat.eq_zero_of_not_pos t,pow_zero]
  haveI : Subsingleton (D i).V := (Nat.card_eq_one_iff_unique.mp h).1
  refine top_unique fun g _ => ?_
  apply (D i).faithful
  ext
  exact Subsingleton.elim _ _

omit [Fintype I] in
theorem same_start : start (live D) = start D := by
  apply le_antisymm
  · refine le_iInf fun i => ?_
    by_cases h : 0 < (D i).d
    · exact iInf_le (fun j : Active D => (live D j).view.ker) ⟨i,h⟩
    rw [inactive D i h]
    exact le_top
  exact le_iInf fun i => iInf_le (fun j => (D j).view.ker) i.val

theorem paid (v : volume D ≤ 2^a) : (primes (live D)).card ≤ a+1 := by
  have n := dimensions ((active_volume D).trans v)
  have t : Fintype.card (Active D) ≤ a := by
    apply le_trans _ n
    simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (Active D)))
      (f := fun _ => 1) (g := fun i => (live D i).d) (fun i _ => i.property))
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  exact Finset.card_image_le.trans (by simpa using t)

end QIso.PrimeCuts

