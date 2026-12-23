import Mathlib.Data.Finite.Sigma
import Quasigroup.DetectedInvariant
import Quasigroup.PrefixPool

/-! Counting the two short lists in the elementary abelian step.
The small bound is on a family of generators of each detector,
with no sparsity assertion for their linear span. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing
open Finset Module
universe u v w x y
variable {k : Type u} [Field k] {I : Type v} {J : Type w}
    {E : I → Type x} [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)]
    {D : J → Type y} [∀ j, AddCommGroup (D j)] [∀ j, Module k (D j)]
    {strip : J → Finset I} {a c n m : ℕ}

open Geometry.Prefix

theorem all_lists [Fintype I] (d : ℕ) (L : List I) (short : L.length ≤ d) :
    L ∈ lists univ d := by
  induction d generalizing L with
  | zero =>
    cases L with
    | nil => simp [lists]
    | cons => simp at short
  | succ d ih =>
    rw [lists]
    cases L with
    | nil => exact mem_insert_self _ _
    | cons i L =>
      exact mem_insert_of_mem (mem_image.mpr ⟨(i,L),mem_product.mpr
        ⟨mem_univ _,ih L (Nat.le_of_succ_le_succ short)⟩,rfl⟩)

theorem short_sets (I : Type v) [Finite I] (d : ℕ) :
    {S : Finset I | S.card ≤ d}.ncard ≤ (Nat.card I+1)^d := by
  letI := Fintype.ofFinite I
  let X := (lists (univ : Finset I) d).image List.toFinset
  have sub : {S : Finset I | S.card ≤ d} ⊆ (X : Set (Finset I)) := by
    intro S h
    exact mem_image.mpr ⟨S.toList,all_lists d _ (by rw [length_toList]; exact h),S.toList_toFinset⟩
  refine (Set.ncard_le_ncard sub).trans ?_
  rw [Set.ncard_coe_finset,Nat.card_eq_fintype_card]
  exact card_image_le.trans (by simpa using lists_bound (univ : Finset I) d)

def dualEquiv (k : Type u) [Field k] (W : Type x) [AddCommGroup W] [Module k W]
    [Finite W] : W ≃ₗ[k] Dual k W := by
  letI : Module.Finite k W := Module.Finite.of_finite
  exact (Basis.ofVectorSpace k W).toDualEquiv

theorem dual_card (k : Type u) [Field k] (W : Type x) [AddCommGroup W] [Module k W]
    [Finite W] : Nat.card (Dual k W) = Nat.card W :=
  Nat.card_congr (dualEquiv k W).symm.toEquiv

abbrev Entry (k : Type u) [Field k] (E : I → Type x) [∀ i, AddCommGroup (E i)]
    [∀ i, Module k (E i)] := Σ i, Dual k (E i)

def assemble (S : Finset (Entry k E)) := ∑ q ∈ S, onSlot k E q.fst q.snd

def sparse (k : Type u) [Field k] (E : I → Type x) [∀ i, AddCommGroup (E i)]
    [∀ i, Module k (E i)] (m : ℕ) :=
  {l : Dual k (Space E) | ∃ S : Finset I, S.card ≤ m ∧ Based S l}

variable [Fintype I]

theorem encode_sparse {l : Dual k (Space E)} (h : l ∈ sparse k E m) :
    ∃ X : Finset (Entry k E), X.card ≤ m ∧ assemble X = l := by
  obtain ⟨S,hs,base⟩ := h
  let e (i : I) : Entry k E := ⟨i,atSlot k E i l⟩
  have inj : Function.Injective e := fun _ _ eq => congrArg Sigma.fst eq
  refine ⟨S.image e,card_image_le.trans hs,?_⟩
  unfold assemble
  rw [sum_image inj.injOn]
  refine Eq.trans (sum_subset (subset_univ S) ?_) (dual_parts l)
  intro i _ hi
  change onSlot k E i (atSlot k E i l) = 0
  rw [base.outside hi,map_zero]

variable [∀ i, Finite (E i)]

theorem sparse_size (k : Type u) [Field k] [∀ i, Module k (E i)]
    (bound : ∀ i, Nat.card (E i) ≤ n) (m : ℕ) :
    (sparse k E m).ncard ≤ (Nat.card I * n + 1)^m := by
  letI : ∀ i, Finite (Dual k (E i)) := fun i => Finite.of_equiv _ (dualEquiv k (E i)).toEquiv
  letI := Fintype.ofFinite (Entry k E)
  let T := {X : Finset (Entry k E) | X.card ≤ m}
  have sub : sparse k E m ⊆ assemble '' T := by
    intro l hl
    obtain ⟨S,h,e⟩ := encode_sparse hl
    exact ⟨S,h,e⟩
  have fin : T.Finite := Set.toFinite _
  refine (Set.ncard_le_ncard sub (fin.image _)).trans ((Set.ncard_image_le fin).trans
    ((short_sets _ m).trans ?_))
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_right
  rw [Entry,Nat.card_sigma,Nat.card_eq_fintype_card]
  have e := sum_le_card_nsmul univ (fun i => Nat.card (Dual k (E i))) n
    (fun i _ => (dual_card _ _).trans_le (bound i))
  simpa only [card_univ,smul_eq_mul] using e

end QIso.Gluing
