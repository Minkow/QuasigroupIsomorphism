import Quasigroup.BinaryEntropy
import Quasigroup.FibreEntropy

/-! Equality flags for two independent observations. We account for
possible collisions away from the distinguished atom. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset
namespace QIso.Entropy.Law
variable {G Ω Δ : Type*} [Fintype Ω] [Fintype Δ] [AddCommGroup G] (μ : Law Ω) (ν : Law Δ)

theorem avg_independent (f : Ω → ℝ) (g : Δ → ℝ) :
    (μ.prod ν).avg (fun w => f w.1*g w.2) = μ.avg f * ν.avg g := by
  rw [avg_prod]
  simp only [avg_mul]
  simp [avg,← mul_assoc,sum_mul,mul_sum]
  rw [sum_comm]

theorem off_centre (X : Ω → G) (c : G) :
    let u := 1 - μ.dist X c
    let s := 1 - (μ.prod μ).dist (minus X X) 0
    2*u*(1-u) ≤ s ∧ s ≤ 2*u := by
  let A := indicator X c
  let D := indicator (minus X X) 0
  have h (w : Ω × Ω) :
      A w.1 + A w.2 - 1 ≤ D w ∧ D w ≤ 1-(A w.1+A w.2)+2*(A w.1*A w.2) := by
    simp only [D,A,indicator,minus,eq_comm (a := (0:G)),sub_eq_zero]
    split_ifs <;> norm_num
    all_goals grind
  have h₁ := (μ.prod μ).avg_mono (fun w => (h w).1)
  have h₂ := (μ.prod μ).avg_mono (fun w => (h w).2)
  rw [avg_sub,avg_add,avg_const,μ.left_avg μ A,μ.right_avg μ A] at h₁
  rw [avg_add,avg_sub,avg_const,avg_add,μ.left_avg μ A,μ.right_avg μ A,avg_mul,
    avg_independent] at h₂
  change 2*(1-μ.avg A)*(1-(1-μ.avg A)) ≤ 1-(μ.prod μ).avg D ∧
    1-(μ.prod μ).avg D ≤ 2*(1-μ.avg A)
  constructor <;> linarith

def pairFlags (X : Ω → G) (c : G) (w : Ω × Ω) := (hit X c w.1,hit X c w.2)
def flags (X : Ω → G) (c : G) (w : Ω × Ω) :=
  (pairFlags X c w,hit (minus X X) 0 w)

omit [Fintype Ω] [AddCommGroup G] in
theorem hit_iff (X : Ω → G) (c : G) (a b : Ω) :
    hit X c a = hit X c b ↔ (c = X a ↔ c = X b) := by
  simp [hit]

omit [Fintype Ω] in
theorem flags_agree (X : Ω → G) (c : G) (w : Ω × Ω)
    (h : c = X w.1 ∨ c = X w.2) (z : Ω × Ω) :
    flags X c w = flags X c z ↔ pairFlags X c w = pairFlags X c z := by
  rw [flags,flags,Prod.mk.injEq,and_iff_left_iff_imp]
  simp only [pairFlags,Prod.mk.injEq,hit_iff,minus]
  intro hh
  rw [eq_comm (a := (0:G)), eq_comm (a := (0:G)), sub_eq_zero,sub_eq_zero]
  grind

omit [AddCommGroup G] in
theorem fixed_hit (X : Ω → G) (c : G) (a : Ω) (h : c = X a) :
    μ.onBlock X (hit X c) a = 0 := by
  apply onBlock_constant
  intro b he
  exact (((hit_iff X c a b).mp he).mp h).symm.trans h

theorem conditional_cost (X : Ω → G) (c : G) (a b : Ω) :
    indicator X c a * μ.onBlock X (hit X c) b +
    indicator X c b * μ.onBlock X (hit X c) a ≤
      (μ.prod μ).onBlock (minus X X) (flags X c) (a,b) := by
  by_cases h : c = X a ∨ c = X b
  · rw [onBlock_change _ _ _ (pairFlags X c) _ (flags_agree X c (a,b) h)]
    apply le_trans _ (μ.conditioned_minus μ X X (hit X c) (hit X c) a b)
    rcases h with h|h
    · rw [indicator,if_pos h,one_mul,μ.fixed_hit X c a h,mul_zero,add_zero]
      exact le_max_right _ _
    · rw [show indicator X c b = 1 from if_pos h,one_mul,μ.fixed_hit X c b h,mul_zero,zero_add]
      exact le_max_left _ _
  · push Not at h
    simpa only [indicator,if_neg h.1,if_neg h.2,zero_mul,add_zero] using
      (μ.prod μ).onBlock_nonneg (minus X X) (flags X c) (a,b)

theorem residual_cost (X : Ω → G) (c : G) :
    2*μ.dist X c * μ.cond X (hit X c) ≤
      (μ.prod μ).cond (minus X X) (hit (minus X X) 0) := by
  have h := (μ.prod μ).avg_mono (fun w => μ.conditional_cost X c w.1 w.2)
  let I := indicator X c
  let H := μ.onBlock X (hit X c)
  have e : (μ.prod μ).avg (fun w => I w.2 * H w.1) = μ.avg H * μ.avg I := by
    simp_rw [mul_comm (I _) (H _)]
    exact μ.avg_independent μ _ _
  rw [avg_add,avg_independent,e,onBlock_avg] at h
  have hr := (μ.prod μ).cond_decreases (minus X X)
    (Y := flags X c) (Z := hit (minus X X) 0) (fun _ _ e => congrArg Prod.snd e)
  unfold I at h
  change _ ≤ (μ.prod μ).avg ((μ.prod μ).onBlock (minus X X) (flags X c)) at h
  rw [onBlock_avg,indicator_avg] at h
  linarith

/-- A large atom forces an actual multiplicative entropy increase. -/
theorem concentrated (X : Ω → G) (c : G) (heavy : 1 - μ.dist X c ≤ 1 / 64) :
    (5/4)*μ.ent X ≤ (μ.prod μ).ent (minus X X) := by
  have h := μ.off_centre X c
  have hb := binary_growth (sub_nonneg.mpr (μ.dist_le_one X c)) heavy h.1 h.2
  have hp : 5/4 ≤ 2*μ.dist X c := by linarith
  have hr := (mul_le_mul_of_nonneg_right hp (μ.cond_bounds X (hit X c)).1).trans
    (μ.residual_cost X c)
  rw [μ.split_atom X c,(μ.prod μ).split_atom (minus X X) 0,mul_add]
  exact add_le_add hb hr

end QIso.Entropy.Law
