import Quasigroup.Search
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# From local charges to a bound on the entire tree

A Calls value is one path's family of active and completed calls, arranged
by recursion depth. The unfinished calls are included in the sums. We
bound a path using the actual parent maps. This prevents accidentally
charging a call once per sibling.
-/
set_option autoImplicit false

namespace QIso
open Finset
namespace Budget
/-- Finite indices for each level, including an unfinished launch. A
level unused by the path is represented by zero indices. -/
structure Calls (d : ℝ) where
  size : ℕ → ℕ
  par : ∀ j, Fin (size (j+1)) → Fin (size j)
  v : ∀ j, Fin (size j) → ℝ
  growth : ∀ j, Fin (size j) → ℝ
  done : ∀ j, Finset (Fin (size j))
  nonneg : ∀ j i, 0 ≤ v j i
  root : ∀ i, v 0 i ≤ d
  shrink : ∀ j i, v (j+1) i ≤ (3/4)*v j (par j i)
  completed : ∀ j i, i ∈ done j → v j i / 2 ≤ growth j i
  intervals : ∀ j, ∑ i ∈ done j, growth j i ≤ d
  pending : ∀ j, (univ \ done j).card ≤ 1

namespace Calls
variable {d : ℝ} (C : Calls d)

theorem upper (j : ℕ) (i : Fin (C.size j)) : C.v j i ≤ (3/4 : ℝ)^j * d := by
  induction j with
  | zero => simpa using C.root i
  | succ j ih =>
    rw [pow_succ]
    linarith [ih (C.par j i), C.shrink j i]

theorem mass (hd : 0 ≤ d) (j : ℕ) : ∑ i, C.v j i ≤ 3*d := by
  have h : ∑ i ∈ univ \ C.done j, C.v j i ≤ d := by
    calc
      _ ≤ ∑ _i ∈ univ \ C.done j, d := by
        apply sum_le_sum
        intro i _
        apply (C.upper j i).trans
        exact mul_le_of_le_one_left hd (pow_le_one₀ (by norm_num) (by norm_num))
      _ = ((univ \ C.done j).card : ℝ) * d := by simp
      _ ≤ d := mul_le_of_le_one_left hd (by exact_mod_cast C.pending j)
  have e := level_mass (C.done j) _ _ (C.completed j) (C.intervals j) h
  rw [add_comm, sum_sdiff (subset_univ _)] at e
  exact e

def layer (j : ℕ) : ℝ :=
  (∑ i, (C.v j i)^2) + ∑ i, C.v j (C.par j i) * C.v (j+1) i

theorem sum_layers (hd : 0 ≤ d) (height : ℕ) :
    ∑ j ∈ range height, C.layer j ≤ 24*d^2 := by
  apply quadratic_charges
  intro j _
  exact per_level univ univ (C.par j) (C.v j) (C.v (j+1)) j hd
    (fun _ _ => mem_univ _) (fun _ _ => C.nonneg _ _) (fun _ _ => C.nonneg _ _)
    (fun _ _ => C.upper _ _) (C.mass hd j) (C.mass hd (j+1))

end Calls

/-- A sequence of replacements inside a single call. The potentials may
also fall for free during a refresh. -/
theorem replacements {v z : ℝ} (hz : 0 < z) (hv : 0 ≤ v) (k : ℕ)
    (u t : ℕ → ℝ) (start : u 0 ≤ v) (finish : 0 ≤ u k)
    (drops : ∀ i < k, u (i+1) ≤ u i - (t i+1)*(8*z)) :
    ∑ i ∈ range k, t i*v ≤ v^2 / (8*z) := by
  calc
    _ ≤ ∑ i ∈ range k, (u i-u (i+1))*v / (8*z) :=
      sum_le_sum fun i hi => replacement_fee hz hv (drops i (mem_range.mp hi))
    _ = (u 0-u k)*v / (8*z) := by rw [← sum_div, ← sum_mul, sum_range_sub']
    _ ≤ _ := by
      rw [sq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hv) (by positivity)

variable {d a z ε : ℝ}
/-- Separate accounting assumptions on one path. We do not assume the
claimed exponent. Ordinary fees include both rapid growth and two batches. -/
structure PathBill (d a z b : ℝ) where
  calls : Calls d
  height : ℕ
  steps : ℕ
  fee : Fin steps → ℝ
  gain : Fin steps → ℝ
  disjoint_time : ∑ i, gain i ≤ d
  ordinary : ∀ i, fee i ≤ (a+3)*gain i*d/z
  joint : ℕ
  batch_time : (joint : ℝ)*(d/(2*z)) ≤ d
  charge : b ≤ d + (∑ i, fee i) + joint*(a*d*z^3) +
      (∑ j ∈ range height, calls.layer j)/(8*z)

theorem PathBill.bound {b : ℝ} (B : PathBill d a z b)
    (hd : 1 ≤ d) (he : 0 < ε) (he' : ε ≤ 1/7)
    (hz : z = (⌊d^ε⌋₊ : ℝ)) (ha : 0 ≤ a) :
    b ≤ 2*(3*a+7)*d^((2 : ℝ)-ε) := by
  have hd0 : 0 < d := by linarith
  have hz0 : 0 < z := by linarith [(window hd he.le he' hz).1]
  have hf : ∑ i, B.fee i ≤ (a+3)*d^2/z := by
    calc
      _ ≤ ∑ i, (a+3)*B.gain i*d/z := sum_le_sum fun i _ => B.ordinary i
      _ = (a+3)*(∑ i, B.gain i)*d/z := by rw [← sum_div, ← sum_mul, ← mul_sum]
      _ ≤ _ := by
        rw [sq, ← mul_assoc]
        gcongr
        exact B.disjoint_time
  have hk := joint_steps hd0 hz0 B.batch_time
  have hq := B.calls.sum_layers hd0.le B.height
  apply exponent hd he he' hz ha
  apply B.charge.trans
  exact add_le_add
    (add_le_add (add_le_add le_rfl hf) (mul_le_mul_of_nonneg_right hk (by positivity)))
    (div_le_div_of_nonneg_right hq (by positivity))

end Budget

namespace Search
variable {α : Type*}

/-- Actual log cost of a path, including a path ending in failure. -/
inductive Path : Search α → ℝ → Prop where
  | terminal (l : List α) : Path (.leaf l) 0
  | step {k : ℕ} {f : Fin k → Search α} {w : ℝ} (i : Fin k)
      (sub : Path (f i) w) : Path (.split k f) (Real.logb 2 k + w)

/-- A zero-way split must be represented as an empty terminal node. -/
inductive Depth : Search α → ℕ → Prop where
  | terminal (l : List α) (h : ℕ) : Depth (.leaf l) h
  | step {k h : ℕ} {f : Fin k → Search α} (pos : 0 < k)
      (sub : ∀ i, Depth (f i) h) : Depth (.split k f) (h+1)

theorem Depth.cost {T : Search α} {h : ℕ} {b : ℝ} (H : T.Depth h)
    (bound : ∀ w, T.Path w → w ≤ b) : T.Cost b h := by
  induction H generalizing b with
  | terminal l h => exact .terminal l h (bound 0 (.terminal l))
  | @step k h f hk sub ih =>
    refine .branch (c := Real.logb 2 k) hk ?_ ?_
    · exact le_of_eq (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
    · intro i
      exact ih i fun w hw => by linarith [bound _ (.step i hw)]

/-- Putting the accounting and the tree bound together. The hypotheses
make explicit precisely what has to be supplied by a concrete search. -/
theorem runtime {T : Search α} {h : ℕ} {d a z ε w : ℝ}
    (H : T.Depth h) (hd : 1 ≤ d) (he : 0 < ε) (he' : ε ≤ 1/7)
    (hz : z = (⌊d^ε⌋₊ : ℝ)) (ha : 0 ≤ a)
    (bills : ∀ b, T.Path b → Nonempty (Budget.PathBill d a z b))
    (hw : 0 ≤ w) (node : w ≤ (2 : ℝ)^(a*d^2/z))
    (depth : (h : ℝ)+1 ≤ (2 : ℝ)^(a*d^2/z)) :
    (T.nodes : ℝ)*w ≤ (2 : ℝ)^((10*a+14)*d^((2 : ℝ)-ε)) := by
  have b := H.cost (b := 2*(3*a+7)*d^((2 : ℝ)-ε)) fun cost hp => by
    obtain ⟨B⟩ := bills _ hp
    exact B.bound hd he he' hz ha
  obtain ⟨h1, _, h2, _⟩ := Budget.window hd he.le he' hz
  have hd0 : 0 < d := by linarith
  have hz0 : 0 < z := by linarith
  have side : a*d^2/z ≤ 2*a*d^((2 : ℝ)-ε) := by
    rw [Real.rpow_sub hd0, Real.rpow_two, ← mul_div_assoc,
      div_le_div_iff₀ hz0 (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ a*d^2 by positivity)]
  apply (b.total hw node).trans
  apply (mul_le_mul_of_nonneg_right depth (by positivity)).trans
  rw [← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

end Search

theorem time_rewrite {d ε n a : ℝ} (hd : 0 < d) (hn : n = (2 : ℝ)^d) :
    (2 : ℝ)^(a*d^((2 : ℝ)-ε)) = n^(a*d^((1 : ℝ)-ε)) := by
  rw [hn, ← Real.rpow_mul (by norm_num), show (2 : ℝ)-ε = 1+(1-ε) by ring,
    Real.rpow_add hd, Real.rpow_one]
  congr 1
  ring

end QIso
