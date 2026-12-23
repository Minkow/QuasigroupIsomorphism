import Quasigroup.Resample
import Quasigroup.Grid

/-! Telescoping a prescribed Boolean pattern, keeping all overlaps. -/
namespace QIso.Fourier
open Finset
noncomputable section
variable {A : Type*} [Fintype A]

theorem abs_mean_cap [Nonempty A] {f : A → ℝ} {r : ℝ} (h : ∀ x, |f x| ≤ r) :
    |mean f| ≤ r := by
  rw [mean, abs_div, Nat.abs_cast]
  exact (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans (mean_bound h)

omit [Fintype A] in
theorem telescope [DecidableEq A] {V : Finset A → ℝ} {r : ℝ}
    (h : ∀ s i, i ∉ s → |V (insert i s) - V s| ≤ r) (s : Finset A) :
    |V s - V ∅| ≤ s.card * r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact (abs_sub_le _ (V s) _).trans (add_le_add (h s i hi) ih)

def coin (b : Bool) (p : ℝ) := if b then p else 1 - p

theorem coin_range (b : Bool) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    coin b p ∈ Set.Icc (0:ℝ) 1 := by
  rcases hp with ⟨h,h'⟩
  cases b <;> simp [coin] <;> constructor <;> linarith

variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G]

def prob (b : Triple I → Bool) (f : G → ℝ) :=
  mean fun a : Arrays I G => ∏ j, coin (b j) (f (cell a j))

def model (b : Triple I → Bool) (f g : G → ℝ) (s : Finset (Triple I)) (j : Triple I) (x : G) :=
  coin (b j) (if j ∈ s then f x else g x)

def hybrid (b : Triple I → Bool) (f g : G → ℝ) (s : Finset (Triple I)) :=
  mean fun a : Arrays I G => ∏ j, model b f g s j (cell a j)

theorem one_cell (b : Triple I → Bool) {f g : G → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    {r : ℝ} (hr : 0 ≤ r) (hc : cube (liftR (f - g)) ≤ r^8)
    (s : Finset (Triple I)) (i : Triple I) (hi : i ∉ s) :
    |hybrid b f g (insert i s) - hybrid b f g s| ≤ r := by
  let rest (a : Arrays I G) := ∏ j ∈ univ.erase i, model b f g s j (cell a j)
  let D (a : Arrays I G) := (f - g) (cell a i) * rest a
  have hD : |mean D| ≤ r := by
    rw [resample_mean i D]
    refine abs_mean_cap fun a => ?_
    have hF : Separated (fun t => rest (resample a i t)) := by
      refine Separated.prod _ (fun j t => model b f g s j (cell (resample a i t) j)) ?_
      intro j hj
      refine miss a (mem_erase.mp hj).1 (w := model b f g s j) fun x => ?_
      have ht := coin_range (b j) (show (if j ∈ s then f x else g x) ∈ Set.Icc (0:ℝ) 1 by
        split <;> [exact hf x; exact hg x])
      rw [model, abs_of_nonneg ht.1]
      exact ht.2
    simp only [D, hit]
    exact hF.box _ hr hc
  let sign : ℝ := if b i then 1 else -1
  have he : hybrid b f g (insert i s) - hybrid b f g s = sign * mean D := by
    rw [hybrid, hybrid, ← mean_sub, ← mean_left]
    refine mean_congr fun a => ?_
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => model b f g s j (cell a j))
      (mem_univ i)]
    have e : (∏ j ∈ univ.erase i, model b f g (insert i s) j (cell a j)) = rest a := by
      refine prod_congr rfl fun j hj => ?_
      simp [model, (mem_erase.mp hj).1]
    rw [e]
    change _ - _ * rest a = _
    simp only [D, model, Pi.sub_apply, mem_insert_self, if_true, if_neg hi, sign, coin]
    split <;> ring
  rw [he, abs_mul, show |sign| = 1 by unfold sign; split <;> simp, one_mul]
  exact hD

theorem pattern_error (b : Triple I → Bool) {f g : G → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    {r : ℝ} (hr : 0 ≤ r) (hc : cube (liftR (f - g)) ≤ r^8) :
    |prob b f - prob b g| ≤ (Fintype.card I : ℝ)^3 * r := by
  have h := telescope (V := hybrid b f g) (one_cell b hf hg hr hc) univ
  simpa only [hybrid, model, mem_univ, notMem_empty, if_true, if_false, card_univ, Triple,
    Fintype.card_prod, Nat.cast_mul, prob, pow_succ, pow_zero, one_mul, mul_assoc] using h

end
end QIso.Fourier
