import Quasigroup.ReturnSimple

/-! The sum of orders of nontrivial direct factors is at most the order of their product, including empty and singleton families. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreSize
open Glue Active Equiv
universe u
variable {G H Z : Type u} [Group G] [Group H] [Group Z]
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19000
open Finset
variable {I J : Type u} {K : I → Type u} [∀ i, Group (K i)] {strip : J → Finset I}
  {A : System K strip} (F : SimpleBuild K)
theorem add_le_mul {n m : ℕ} (h : 2 ≤ n) (g : 2 ≤ m) : n+m ≤ n*m := by
  nlinarith

theorem prices {X : Type u} (d : X → ℕ) (h : ∀ x, 2 ≤ d x) (S : Finset X) :
    ∑ x ∈ S, d x ≤ ∏ x ∈ S, d x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [sum_insert hx,prod_insert hx]
    by_cases p : S.Nonempty
    · obtain ⟨y,hy⟩ := p
      have big : 2 ≤ ∑ t ∈ S, d t := (h y).trans
        (Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hy)
      exact (Nat.add_le_add_left ih _).trans (add_le_mul (h x) (big.trans ih))
    rw [Finset.not_nonempty_iff_eq_empty.mp p]
    simp

theorem total (i : I) : ∑ j, Nat.card (F.T i j) ≤ Nat.card (K i) := by
  rw [Nat.card_congr (F.split i).toEquiv,Nat.card_pi]
  exact prices _ (fun _ => Finite.one_lt_card) _

variable [Fintype I]

theorem all_factors : Nat.card (Σ a : F.Index, F.Factor a) ≤ ∑ i, Nat.card (K i) := by
  rw [Nat.card_sigma,Fintype.sum_sigma]
  exact Finset.sum_le_sum (fun i _ => total F i)
end QIso.FibreSize

