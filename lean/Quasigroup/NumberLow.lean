import Quasigroup.NumberSource

/-! Use the source coefficient vector on the target side and keep only maps of small image. The target need not reproduce the source search order. -/
set_option autoImplicit false
namespace QIso.Numbering
open Finset Cluster
universe u v w i j s t
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {K : Type w} [Field K] [Module K Y] {r n R : ℕ}
  {B : Fin n → X →+ Y} {L : X →+ Y}
attribute [local instance] Interpolate.homEq
variable [Fintype X] [DecidableEq Y] [Fintype K]
  {A : List (X →+ Y)} {ks : List K}

def nonzero (f : X →+ Y) (x : X) := decide (f x ≠ 0)

omit [Fintype X] [Fintype K] in
theorem witness {xs : List X} (full : ∀ x, x ∈ xs)
    {c : Fin n → K} (h : combo K B c ≠ 0) :
    ∃ x, xs.find? (nonzero (mix B c)) = some x ∧ combo K B c x ≠ 0 := by
  rw [mix_eq]
  cases v : xs.find? (nonzero (combo K B c)) with
  | none =>
    apply (h _).elim
    ext x
    by_contra e
    exact List.find?_eq_none.mp v x (full x) (decide_eq_true e)
  | some x => exact ⟨x,rfl,by simpa only [nonzero,decide_eq_true_eq] using List.find?_some v⟩

def tuples (S : Finset (X →+ Y)) (n : ℕ) :=
  Fintype.piFinset (fun _ : Fin n => S)

omit [Fintype X] [DecidableEq Y] in
theorem tuple_count (S : Finset (X →+ Y)) (n : ℕ) : (tuples S n).card = S.card^n := by
  rw [tuples,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]

def store (S : Finset (X →+ Y)) (c : Fin n → K) (R : ℕ) :=
  (tuples S n).biUnion fun F =>
    let T := univ.image (⇑(mix F c))
    if T.card ≤ R then T.erase 0 else ∅

omit [Fintype K] in
theorem store_bound (S : Finset (X →+ Y)) (c : Fin n → K) (R : ℕ) :
    (store S c R).card ≤ S.card^n * R := by
  rw [← tuple_count]
  apply card_biUnion_le_card_mul
  intro F _
  dsimp only
  split
  · exact (card_le_card (erase_subset _ _)).trans (by assumption)
  exact (card_empty.trans_le (Nat.zero_le _))

omit [Fintype K] in
theorem stored {S : Finset (X →+ Y)} {x : X} {c : Fin n → K}
    (m : ∀ i, B i ∈ S) (s : volume (combo K B c) ≤ R) (e : combo K B c x ≠ 0) :
    combo K B c x ∈ store S c R := by
  refine mem_biUnion.mpr ⟨B,Fintype.mem_piFinset.mpr m,?_⟩
  dsimp only
  rw [mix_eq,weight,if_pos s]
  exact mem_erase.mpr ⟨e,mem_image_of_mem _ (mem_univ _)⟩

end QIso.Numbering

