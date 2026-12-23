import Quasigroup.MedianAdd

/-! Every element of the metric ball occurs among explicit lists. The covering family itself need not respect coordinate changes. -/
set_option autoImplicit false
namespace QIso.Median
open Finset
universe u v w t s i j
open Sampler Interpolate
variable {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {U V : AddSubgroup G} {P : Finset G} {k : ℕ} {xs : List G}

def descriptions (xs : List G) (P : Finset G) (k : ℕ) : Finset (List G) :=
  (cuts xs P k ×ˢ words univ k).image fun z => z.2 ++ portion xs z.1

theorem count_descriptions (xs : List G) (P : Finset G) (k : ℕ) :
    (descriptions xs P k).card ≤ (Fintype.card G+1)^(3*k) := by
  apply card_image_le.trans
  rw [card_product]
  refine (Nat.mul_le_mul (cuts_bound _ _ _) (word_count _ _)).trans ?_
  rw [card_univ,← mul_pow,pow_mul]
  apply Nat.pow_le_pow_left
  have h : Fintype.card G^2+1 ≤ (Fintype.card G+1)^2 := by
    rw [add_sq]; simp only [one_pow]; omega
  exact (Nat.mul_le_mul_right _ h).trans_eq (by ring)

theorem ball (full : ∀ x, x ∈ xs) (rep : Names P V)
    (close : gap U V < 2^k) :
    ∃ l ∈ descriptions xs P k, gen l = U := by
  have down := ratio_lt ((right _ _).trans_lt close)
  have up := ratio_lt ((left _ _).trans_lt close)
  rw [inf_comm U V] at up
  obtain ⟨T,e,hT⟩ := descend full rep inf_le_left down
  have t := portion_gen full hT
  obtain ⟨l,h,a⟩ := ascend (U := U) (s := portion xs T) full (by rw [t]; exact inf_le_right)
    (k := k) (by rw [t]; exact up)
  exact ⟨_,mem_image.mpr ⟨(T,l),mem_product.mpr ⟨e,h⟩,rfl⟩,a⟩

open scoped Classical in
noncomputable def pool (xs : List G) (P : Finset G) (k : ℕ) : Finset (AddSubgroup G) :=
  (descriptions xs P k).image gen

theorem contains {K : ℕ} (full : ∀ x, x ∈ xs) (rep : Names P V) (fuel : K < 2^k) :
    Within (pool xs P k) V K := fun _ h => by
  classical
  exact mem_image.mpr (ball full rep (h.trans_lt fuel))

end QIso.Median

