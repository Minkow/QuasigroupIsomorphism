import Quasigroup.SamplerTree

/-! Enumerate all ordered seeds of bounded length from a finite alphabet. -/
set_option autoImplicit false
namespace QIso.Interpolate
open Finset Sampler
universe u v w t

variable {Z : Type u} [DecidableEq Z] (E : Finset Z)

def words : ℕ → Finset (List Z)
  | 0 => {[]}
  | k+1 =>
    let V := words k
    insert [] (E.biUnion fun a => V.image (List.cons a))

theorem includes {s : List Z} (h : ∀ x ∈ s, x ∈ E) {k : ℕ} (hk : s.length ≤ k) :
    s ∈ words E k := by
  induction k generalizing s with
  | zero =>
    cases s with
    | nil => exact mem_singleton_self _
    | cons _ _ => simp at hk
  | succ k ih =>
    cases s with
    | nil => exact mem_insert_self _ _
    | cons x s =>
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨x,h _ List.mem_cons_self,
        mem_image.mpr ⟨s,ih (fun y e => h _ (List.mem_cons_of_mem _ e))
          (Nat.le_of_succ_le_succ hk),rfl⟩⟩)

theorem word_count (k : ℕ) : (words E k).card ≤ (E.card+1)^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words,pow_succ',add_one_mul]
    apply (card_insert_le _ _).trans
    exact Nat.add_le_add (card_biUnion_le_card_mul _ _ _
      (fun _ _ => card_image_le.trans ih)) (Nat.pow_pos (Nat.succ_pos _))

end QIso.Interpolate

