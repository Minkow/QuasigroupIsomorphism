import Quasigroup.Missing
import Quasigroup.Prediction

/-! The actual conditional mean, including empty target fibres, Fourier
expansion on the value space and the exact majority loss. -/
namespace QIso.Fourier
open Finset
open scoped ComplexConjugate
noncomputable section
variable {A G : Type*} [Fintype G] [DecidableEq A]

def fibre (π : G → A) (a : A) := univ.filter (fun x => π x = a)
def value (π : G → A) (f : G → ℝ) (a : A) :=
  (∑ x ∈ fibre π a, f x) / (fibre π a).card
def project (π : G → A) (f : G → ℝ) (x : G) := value π f (π x)

theorem value_sum (π : G → A) (f : G → ℝ) (a : A) :
    ((fibre π a).card : ℝ) * value π f a = ∑ x ∈ fibre π a, f x := by
  by_cases he : fibre π a = ∅
  · simp [he]
  · have hz : ((fibre π a).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he))
    rw [value, mul_div_cancel₀ _ hz]

theorem value_range (π : G → A) {f : G → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (a : A) :
    value π f a ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (sum_nonneg fun x _ => (hf x).1) (by positivity), ?_⟩
  by_cases he : fibre π a = ∅
  · simp [value, he]
  · have hz : 0 < ((fibre π a).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr he))
    rw [value, div_le_iff₀ hz, one_mul]
    simpa using sum_le_sum (s := fibre π a) (g := fun _ => (1:ℝ)) (fun i _ => (hf i).2)

theorem project_range (π : G → A) {f : G → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (x : G) :
    project π f x ∈ Set.Icc (0:ℝ) 1 := value_range π hf _

theorem centered (π : G → A) (f : G → ℝ) (a : A) :
    (∑ x ∈ fibre π a, (f x - project π f x)) = 0 := by
  rw [sum_sub_distrib, sub_eq_zero, ← value_sum π f a]
  symm
  calc
    _ = ∑ _x ∈ fibre π a, value π f a :=
      sum_congr rfl fun x hx => by rw [project, (mem_filter.mp hx).2]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

variable [Fintype A]

theorem orthogonal (π : G → A) (f : G → ℝ) (w : A → ℂ) :
    mean (fun x => Complex.ofReal (f x - project π f x) * w (π x)) = 0 := by
  rw [mean, ← sum_fiberwise univ π, sum_eq_zero, zero_div]
  intro a _
  calc
    _ = (∑ x ∈ fibre π a, Complex.ofReal (f x - project π f x)) * w a := by
      rw [sum_mul]
      exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    _ = 0 := by rw [← Complex.ofReal_sum, centered, Complex.ofReal_zero, zero_mul]

def majority (π : G → A) (u : G → Bool) (x : G) : Bool :=
  decide (1 - project π (bit u) x ≤ project π (bit u) x)

theorem majority_loss (π : G → A) (u : G → Bool) :
    mean (fun x => if majority π u x ≠ u x then (1:ℝ) else 0) =
    mean (uncertainty (project π (bit u))) := by
  rw [mean, mean, ← sum_fiberwise univ π, ← sum_fiberwise univ π (uncertainty _)]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  let p := value π (bit u) a
  have he (x : G) (hx : x ∈ fibre π a) : project π (bit u) x = p := by
    rw [project, (mem_filter.mp hx).2]
  have ht : (∑ x ∈ fibre π a, uncertainty (project π (bit u)) x) =
      (fibre π a).card * min p (1-p) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => by rw [uncertainty, he _ hx]
  refine Eq.trans ?_ ht.symm
  by_cases h : 1-p ≤ p
  · rw [min_eq_right h, mul_sub, mul_one]
    calc
      _ = ∑ x ∈ fibre π a, (1 - bit u x) := by
        refine sum_congr rfl fun x hx => ?_
        simp only [majority, he x hx, decide_eq_true h, bit]
        cases u x <;> norm_num
      _ = _ := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← value_sum]
  · rw [min_eq_left (le_of_not_ge h), show p = _ from rfl, value_sum]
    refine sum_congr rfl fun x hx => ?_
    simp only [majority, he x hx, decide_eq_false h, bit]
    cases u x <;> norm_num

variable [AddCommGroup A] [AddCommGroup G]

omit [Fintype G] [AddCommGroup G] in
theorem small_lift {f : G → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) : Small (liftR f) := by
  intro x
  rw [liftR, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf x).1]
  exact (hf x).2

omit [Fintype G] [AddCommGroup G] in
theorem small_sub {f g : G → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) : Small (liftR f - liftR g) := by
  intro x
  rw [Pi.sub_apply, liftR, liftR, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (hg x).1).trans (hf x).2,
    (sub_le_self _ (hf x).1).trans (hg x).2⟩

theorem predictor_eq (π : G → A) (q : Dual A → Phase G)
    (hq : ∀ χ x, (q χ).q x = χ (π x)) (f : G → ℝ) :
    predict q (hat (liftR (value π f))) = liftR (project π f) := by
  funext x
  simp only [predict, hq, inversion]
  rfl

theorem project_orth (π : G → A) (q : Dual A → Phase G)
    (hq : ∀ χ x, (q χ).q x = χ (π x)) (f : G → ℝ) (χ : Dual A) :
    mean ((q χ).remove (liftR f - liftR (project π f))) = 0 := by
  convert orthogonal π f (fun a => conj (χ a)) using 2
  funext x
  simp [Phase.remove, liftR, hq]

end
end QIso.Fourier
