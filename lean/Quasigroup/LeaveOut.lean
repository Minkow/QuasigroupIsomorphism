import Quasigroup.Essential
import Quasigroup.Masking

/-! The fresh-difference bound and joint selection of one good sample.
There is a separate argument for a vanishing expected cost. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy
open Law
variable {Ω G : Type*} [Fintype Ω] [AddCommGroup G]

namespace Law
variable (μ : Law Ω)

def outside (X : Ω → G) (J : AddSubgroup G) :=
  μ.avg fun w => if X w ∈ J then 0 else 1

theorem outside_nonneg (X : Ω → G) (J : AddSubgroup G) : 0 ≤ μ.outside X J := by
  rw [← μ.avg_const 0]
  exact μ.avg_mono fun _ => by split <;> norm_num

omit [Fintype Ω] in
theorem tick_head (X : Ω → G) {t : ℕ} (a : Ω) (w : Fin t → Ω) :
    tick (X ∘ Fin.cons a w) (0 : Fin (t+1)) = if X a ∈ generated (X ∘ w) then 0 else 1 := by
  have e : ((X ∘ Fin.cons a w) : Fin (t+1) → G) '' {0}ᶜ = Set.range (X ∘ w) := by
    rw [← Fin.range_succ, ← Set.range_comp]
    exact congrArg Set.range (funext fun i => by simp)
  rw [tick,other,e]
  simp [generated]

theorem leave_out [Fintype G] (X : Ω → G) (t : ℕ) :
    ((t:ℝ)+1) * (μ.iid (Fin t)).avg (fun w => μ.outside X (generated (X ∘ w))) ≤
    Real.logb 2 (Fintype.card G) := by
  have h := μ.tick_avg X (0 : Fin (t+1))
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one,split_iid,avg_prod] at h
  simp only [tick_head] at h
  rw [avg_swap] at h
  exact h

theorem avg_witness (f : Ω → ℝ) : ∃ w, f w ≤ μ.avg f := by
  haveI := μ.nonempty
  obtain ⟨w,_,hw⟩ := exists_min_image univ f univ_nonempty
  exact ⟨w,(μ.avg_const (f w)).symm.le.trans
    (μ.avg_mono fun a => hw a (mem_univ _))⟩

theorem avg_zero {g : Ω → ℝ} (hg : ∀ w, 0 ≤ g w) (he : μ.avg g ≤ 0) (w : Ω) :
    g w = 0 := by
  have h := (single_le_sum (f := fun i => μ.p i*g i)
    (fun i _ => mul_nonneg (μ.pos i).le (hg i)) (mem_univ w)).trans he
  exact le_antisymm (nonpos_of_mul_nonpos_right h (μ.pos w)) (hg w)

/-- Weighted averaging avoids assuming the two favorable events independent. -/
theorem good_sample (f g : Ω → ℝ) {r : ℝ}
    (hf : ∀ w, 0 ≤ f w) (hg : ∀ w, 0 ≤ g w)
    (af : μ.avg f ≤ 1/256) (ag : μ.avg g ≤ r) :
    ∃ w, f w ≤ 1/64 ∧ g w ≤ 2*r := by
  have hr : 0 ≤ r :=
    (μ.avg_const 0).symm.le.trans ((μ.avg_mono hg).trans ag)
  rcases hr.eq_or_lt with h|h
  · subst r
    obtain ⟨w,hw⟩ := μ.avg_witness f
    exact ⟨w,by linarith,by rw [μ.avg_zero hg ag w]; norm_num⟩
  obtain ⟨w,hw⟩ := μ.avg_witness fun i => (128*r)*f i+g i
  rw [avg_add,avg_mul] at hw
  have hu : (128*r)*f w+g w ≤ 3*r/2 := by
    linarith [mul_le_mul_of_nonneg_left af (show 0 ≤ 128*r by positivity)]
  refine ⟨w,?_,?_⟩
  · apply le_of_mul_le_mul_left _ h
    linarith [hg w]
  · linarith [mul_nonneg hr (hf w)]
end Law

namespace Mask
open Prob
theorem joint_sample [Fintype G] (Y : Prob G) {t : ℕ} {n r : ℝ}
    (hn : Real.logb 2 (Fintype.card G) ≤ n) (ht : 256*n ≤ (t:ℝ))
    (cost : (samples Y.draw t).avg (fun w => Y.cost (span Y.val w)) ≤ r) :
    ∃ J : AddSubgroup G,
      (Y.draw.prod Y.draw).outside (minus Y.val Y.val) J ≤ 1/64 ∧ Y.cost J ≤ 2*r := by
  let μ := Y.draw.prod Y.draw
  let f (w : Samples (Occupied Y.p) t) := μ.outside (minus Y.val Y.val) (span Y.val w)
  have h : ((t:ℝ)+1)*(samples Y.draw t).avg f ≤ n :=
    (μ.leave_out (minus Y.val Y.val) t).trans hn
  have low : (samples Y.draw t).avg f ≤ 1/256 := by
    apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ)+1 by positivity)
    linarith
  obtain ⟨w,hw,hg⟩ := (samples Y.draw t).good_sample f _
    (fun _ => μ.outside_nonneg _ _) (fun _ => Y.cost_nonneg _) low cost
  exact ⟨span Y.val w,hw,hg⟩
end Mask
end QIso.Entropy
