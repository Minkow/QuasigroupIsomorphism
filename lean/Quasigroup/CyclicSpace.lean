import Quasigroup.OrbitList
import Mathlib.Algebra.Group.Action.End
import Mathlib.Data.Finset.Union

/-! Executable orbit-span search on an explicit vector domain.
All sets are represented by their elements. The time is polynomial in
the number of vectors and in the list length, which is enough at this
point of the tensor algorithm. -/
set_option autoImplicit false
namespace QIso.CyclicScan
open Schreier Short
universe u v
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
  [DecidableEq V] (S : List G)

def expand (T : Finset V) : Finset V :=
  T ∪ T.biUnion fun x => T.image (x - ·) ∪ ((letters S).map (· • x)).toFinset

theorem grows (T : Finset V) : T ⊆ expand S T := Finset.subset_union_left

theorem member (T : Finset V) (y : V) :
    y ∈ expand S T ↔ y ∈ T ∨ ∃ x ∈ T, (∃ b ∈ T, x-b = y) ∨
      (∃ g ∈ letters S, g • x = y) := by
  simp only [expand,Finset.mem_union,Finset.mem_biUnion,Finset.mem_image,
    List.mem_toFinset,List.mem_map]

def grow : ℕ → Finset V → Finset V
  | 0, T => T
  | n+1, T =>
    let U := expand S T
    if U = T then T else grow n U

theorem contains (T : Finset V) (n : ℕ) : T ⊆ grow S n T := by
  induction n generalizing T with
  | zero => exact Finset.Subset.refl T
  | succ n ih =>
    simp only [grow]
    split
    · exact Finset.Subset.refl _
    exact (grows S _).trans (ih _)

theorem settles [Fintype V] (n : ℕ) (T : Finset V) (budget : Fintype.card V ≤ n + T.card) :
    expand S (grow S n T) = grow S n T := by
  induction n generalizing T with
  | zero =>
    apply (Finset.eq_of_subset_of_card_le (grows S T) _).symm
    exact (Finset.card_le_univ _).trans (by simpa using budget)
  | succ n ih =>
    simp only [grow]
    split
    · assumption
    rename_i ne
    have h := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨grows S T,Ne.symm ne⟩)
    apply ih
    omega

variable [Fintype V]

def cyclic (x : V) := grow S (Fintype.card V) {0,x}

structure Closed (T : Finset V) : Prop where
  zero : (0:V) ∈ T
  sub : ∀ x ∈ T, ∀ y ∈ T, x-y ∈ T
  act : ∀ g ∈ groupOf S, ∀ x ∈ T, g • x ∈ T

theorem self (x : V) : x ∈ cyclic S x :=
  contains S _ _ (by simp)

theorem closed (x : V) : Closed S (cyclic S x) := by
  let T := cyclic S x
  have stable : expand S T = T := settles S _ _ (Nat.le_add_right _ _)
  have step (g : G) (hg : g ∈ letters S) (a : V) (ha : a ∈ T) : g • a ∈ T :=
    stable ▸ (member S T _).mpr (.inr ⟨a,ha,.inr ⟨g,hg,rfl⟩⟩)
  refine ⟨contains S _ _ (by simp),?_,?_⟩
  · intro a ha b hb
    change a - b ∈ T
    exact stable ▸ (member S T _).mpr (.inr ⟨a,ha,.inl ⟨b,hb,rfl⟩⟩)
  intro g hg
  have proof : (∀ a ∈ T, g • a ∈ T) ∧ (∀ a ∈ T, g⁻¹ • a ∈ T) := by
    induction hg using Subgroup.closure_induction with
    | mem g h =>
      exact ⟨step g (List.mem_append_left _ h),
        step g⁻¹ (List.mem_append_right _ (List.mem_map_of_mem h))⟩
    | one => simp
    | mul g k _ _ a b =>
      rw [mul_inv_rev]
      simp only [mul_smul]
      exact ⟨fun _ h => a.1 _ (b.1 _ h),fun _ h => b.2 _ (a.2 _ h)⟩
    | inv g _ a => rw [inv_inv]; exact a.symm
  exact proof.1

theorem smallest {T : Finset V} (h : Closed S T) {x : V} (hx : x ∈ T) :
    cyclic S x ⊆ T := by
  have ext (A : Finset V) (a : A ⊆ T) : expand S A ⊆ T := by
    intro y hy
    rcases (member S A y).mp hy with k | ⟨v,hv,⟨u,hu,rfl⟩ | ⟨g,hg,rfl⟩⟩
    · exact a k
    · exact h.sub _ (a hv) _ (a hu)
    exact h.act _ (letters_mem hg) _ (a hv)
  have aux (n : ℕ) (A : Finset V) (a : A ⊆ T) : grow S n A ⊆ T := by
    induction n generalizing A with
    | zero => exact a
    | succ n ih =>
      simp only [grow]
      split
      · exact a
      exact ih _ (ext _ a)
  refine aux (Fintype.card V) {0,x} ?_
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact h.zero
  obtain rfl := Finset.mem_singleton.mp hy
  exact hx

end QIso.CyclicScan
