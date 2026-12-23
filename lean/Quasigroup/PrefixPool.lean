import Quasigroup.FixedRound

/-! Encoding the ordered parameter list and prefix at a destination.
There is no injectivity assumption on the entries of either list. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Prefix
open Finset
universe v
variable {X : Type v} [DecidableEq X] {A : Finset X}

def pool (A S : Finset X) := univ.filter fun x : ↥A => x.val ∈ S

theorem pool_bound (A S : Finset X) : (pool A S).card ≤ S.card :=
  card_le_card_of_injOn Subtype.val (fun _ hx => (mem_filter.mp hx).2) Subtype.val_injective.injOn

def lists {B : Type*} [DecidableEq B] (T : Finset B) : ℕ → Finset (List B)
  | 0 => {[]}
  | k+1 => insert [] ((T ×ˢ lists T k).image (fun p => p.1 :: p.2))

theorem lists_bound {B : Type*} [DecidableEq B] (T : Finset B) (k : ℕ) :
    (lists T k).card ≤ (T.card+1)^k := by
  induction k with
  | zero => simp [lists]
  | succ k ih =>
    rw [lists]
    apply (card_insert_le _ _).trans
    apply le_trans (Nat.add_le_add_right card_image_le _)
    rw [card_product,pow_succ',add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.one_le_pow _ _ (by omega))

theorem in_pool {L : List (↥A)} {S : Finset X} {s : ℕ}
    (size : L.length ≤ s) (support : L.toFinset.image Subtype.val ⊆ S) :
    L ∈ lists (pool A S) s := by
  induction s generalizing L with
  | zero =>
    cases L with
    | nil => simp [lists]
    | cons => simp at size
  | succ s ih =>
    rw [lists]
    cases L with
    | nil => exact mem_insert_self _ _
    | cons a L =>
      rw [List.toFinset_cons,image_insert,insert_subset_iff] at support
      rw [List.length_cons] at size
      exact mem_insert_of_mem (mem_image.mpr ⟨(a,L),mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,support.1⟩,ih (Nat.le_of_succ_le_succ size) support.2⟩,rfl⟩)

end QIso.Geometry.Prefix
