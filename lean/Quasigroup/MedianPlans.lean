import Quasigroup.MedianWeight

/-! If the allowed word length is already large enough to generate every subgroup, skip all cuts. -/
set_option autoImplicit false
namespace QIso.Median
open Finset
universe u v w t s i j
open Sampler Interpolate
variable {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {U V : AddSubgroup G} {P : Finset G} {k : ℕ} {xs : List G}

def plans (xs : List G) (P : Finset G) (k : ℕ) : Finset (List G) :=
  if (Fintype.card G).log2 ≤ k then words univ (Fintype.card G).log2
  else descriptions xs P k

theorem plan_bound (xs : List G) (P : Finset G) (k : ℕ) :
    (plans xs P k).card ≤ (Fintype.card G+1)^(3*k) := by
  unfold plans
  split
  · next h =>
    apply (word_count _ _).trans
    rw [card_univ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact count_descriptions _ _ _

theorem universal (full : ∀ x, x ∈ xs) (U : AddSubgroup G) :
    ∃ l ∈ words univ (Fintype.card G).log2, gen l = U := by
  classical
  let u := xs.filter fun x => decide (x ∈ U)
  have hl : ∀ x, x ∈ u ↔ x ∈ U := by
    intro x
    simp only [u,List.mem_filter,full,true_and,decide_eq_true_eq]
  refine ⟨extra [] u,includes _ (fun _ _ => mem_univ _) (Nat.le_of_lt_succ (short_list _ _)),?_⟩
  apply le_antisymm
  · exact (AddSubgroup.closure_le _).mpr fun x e =>
      (hl _).mp ((extracted _ _).subset e)
  intro x hx
  simpa only [List.append_nil] using spans [] u x ((hl _).mpr hx)

theorem covers_ball (full : ∀ x, x ∈ xs) (rep : Names P V) (close : gap U V < 2^k) :
    ∃ l ∈ plans xs P k, gen l = U := by
  unfold plans
  split
  · exact universal full _
  exact ball full rep close

end QIso.Median

