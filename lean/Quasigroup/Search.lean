import Quasigroup.Budget
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite search trees (§§3–4)

A terminal rejection counts as a leaf with no answers. An internal node has
one slot for each choice actually tried. It is unnecessary for the choices
to be disjoint or the root-to-leaf costs to be identical.
-/
set_option autoImplicit false

namespace QIso
universe u
inductive Search (α : Type u) where
  | leaf (answers : List α)
  | split (k : ℕ) (branches : Fin k → Search α)

namespace Search
open Finset
variable {α : Type u}

def accepts : Search α → α → Prop
  | .leaf l, x => x ∈ l
  | .split _ f, x => ∃ i, (f i).accepts x

/-- This tests a tree after replay. The validity of the transitions still
has to be established by the algorithm that produces the tree. -/
def empty : Search α → Bool
  | .leaf l => l.isEmpty
  | .split k f => decide (∀ i : Fin k, (f i).empty = true)

theorem empty_iff (T : Search α) : T.empty = true ↔ ¬ ∃ x, T.accepts x := by
  induction T with
  | leaf l => cases l <;> simp [empty, accepts]
  | split k f ih =>
    simp only [empty, decide_eq_true_eq, ih, accepts]
    constructor
    · rintro h ⟨x, i, hx⟩
      exact h i ⟨x, hx⟩
    · rintro h i ⟨x, hx⟩
      exact h ⟨x, i, hx⟩

/-- The two local obligations are recovery of every solution and soundness
of the choices after projection. -/
inductive Valid : Search α → (α → Prop) → Prop where
  | terminal (l : List α) (P : α → Prop)
      (check : ∀ x, x ∈ l ↔ P x) : Valid (.leaf l) P
  | branch {k : ℕ} {f : Fin k → Search α} (P : α → Prop) (Q : Fin k → α → Prop)
      (cover : ∀ x, P x → ∃ i, Q i x)
      (sound : ∀ i x, Q i x → P x)
      (sub : ∀ i, Valid (f i) (Q i)) : Valid (.split k f) P

theorem Valid.exact {T : Search α} {P : α → Prop} (h : T.Valid P) (x : α) :
    T.accepts x ↔ P x := by
  induction h with
  | terminal l P check => exact check x
  | branch P Q cover sound sub ih =>
    constructor
    · rintro ⟨i, hi⟩
      exact sound i x ((ih i).mp hi)
    · intro hx
      obtain ⟨i, hi⟩ := cover x hx
      exact ⟨i, (ih i).mpr hi⟩

theorem Valid.rejection {T : Search α} {P : α → Prop} (h : T.Valid P) :
    T.empty = true ↔ ¬ ∃ x, P x := by
  simp only [empty_iff, h.exact]

def leaves : Search α → ℕ
  | .leaf _ => 1
  | .split _ f => ∑ i, (f i).leaves

def nodes : Search α → ℕ
  | .leaf _ => 1
  | .split _ f => 1 + ∑ i, (f i).nodes

/-- Remaining logarithmic budget b and a depth limit h. -/
inductive Cost : Search α → ℝ → ℕ → Prop where
  | terminal (l : List α) {b : ℝ} (h : ℕ) (nonneg : 0 ≤ b) :
      Cost (.leaf l) b h
  | branch {k : ℕ} {f : Fin k → Search α} {b c : ℝ} {h : ℕ}
      (positive : 0 < k) (price : (k : ℝ) ≤ (2 : ℝ)^c)
      (sub : ∀ i, Cost (f i) (b-c) h) : Cost (.split k f) b (h+1)

/-- Equal mass splitting, expressed without division by child counts. -/
theorem Cost.bound {T : Search α} {b : ℝ} {h : ℕ} (H : T.Cost b h) :
    1 ≤ T.leaves ∧ (T.leaves : ℝ) ≤ (2 : ℝ)^b ∧ T.nodes ≤ (h+1)*T.leaves := by
  induction H with
  | terminal l h nonneg =>
    simp only [leaves, nodes, Nat.cast_one, mul_one]
    exact ⟨le_rfl, Real.one_le_rpow (by norm_num) nonneg, by omega⟩
  | @branch k f b c h positive price sub ih =>
    simp only [leaves, nodes]
    have hl : 1 ≤ ∑ i, (f i).leaves := by
      let i : Fin k := ⟨0, positive⟩
      exact (ih i).1.trans (single_le_sum (f := fun j => (f j).leaves)
        (fun _ _ => Nat.zero_le _) (mem_univ i))
    refine ⟨hl, ?_, ?_⟩
    · rw [Nat.cast_sum]
      calc
        _ ≤ ∑ _i : Fin k, (2 : ℝ)^(b-c) := sum_le_sum fun i _ => (ih i).2.1
        _ = k * (2 : ℝ)^(b-c) := by simp
        _ ≤ (2 : ℝ)^c * 2^(b-c) := mul_le_mul_of_nonneg_right price (by positivity)
        _ = (2 : ℝ)^b := by rw [← Real.rpow_add (by norm_num), add_sub_cancel]
    · rw [add_mul, one_mul, mul_sum, add_comm (∑ _, _) (∑ _, _)]
      exact Nat.add_le_add hl (sum_le_sum fun i _ => (ih i).2.2)

/-- Add the per-node cost only once after counting nodes. -/
theorem Cost.total {T : Search α} {b : ℝ} {h : ℕ} (H : T.Cost b h)
    {w c : ℝ} (hw : 0 ≤ w) (node : w ≤ (2 : ℝ)^c) :
    (T.nodes : ℝ) * w ≤ ((h : ℝ)+1) * (2 : ℝ)^(b+c) := by
  have Hn : (T.nodes : ℝ) ≤ ((h : ℝ)+1) * (T.leaves : ℝ) := by exact_mod_cast H.bound.2.2
  calc
    _ ≤ (((h : ℝ)+1) * (2 : ℝ)^b) * (2 : ℝ)^c :=
      mul_le_mul (Hn.trans (mul_le_mul_of_nonneg_left H.bound.2.1 (by positivity)))
        node hw (by positivity)
    _ = _ := by rw [Real.rpow_add (by norm_num), mul_assoc]

end Search
end QIso
