import Quasigroup.EnergySize

/-! Frequent values of a finite observation, including the whole fiber at equality. The same estimate is used for slopes and for popular sums. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Energy
open Finset
universe u v w t
variable {A : Type u} {B : Type v} {C : Type w}

variable [Fintype B]
variable (S : Finset A) (f : A → B) (h : ℝ)
def freq (b : B) := num (S.filter (fun a => f a = b))
def common := univ.filter (fun b => h ≤ freq S f b)

omit [Fintype B] in
theorem freq_le (b : B) : freq S f b ≤ num S := num_mono (filter_subset _ _)

omit [Fintype B] in
theorem freq_sum (T : Finset B) : ∑ b ∈ T, freq S f b =
    num (S.filter (fun a => f a ∈ T)) := by
  simp only [freq,num,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter S T f]

theorem total : ∑ b, freq S f b = num S := by rw [freq_sum]; simp

theorem is_common (b : B) : b ∈ common S f h ↔ h ≤ freq S f b := by simp [common]

theorem common_bound : num (common S f h) * h ≤ num S := by
  apply (many (g := freq S f) (fun b e => (is_common S f h b).mp e)).trans
  rw [freq_sum]
  exact num_mono (filter_subset _ _)

omit [Fintype B] in
theorem freq_on {T : Finset A} (e : T ⊆ S) (b : B) :
    freq T f b ≤ freq S f b :=
  num_mono (filter_subset_filter _ e)

omit [Fintype B] in
theorem occurs {T : Finset B} (v : ∀ x ∈ S, f x ∈ T) :
    ∑ b ∈ T, freq S f b = num S := by
  rw [freq_sum,filter_eq_self.mpr v]

omit [Fintype B] in
theorem popular {T : Finset B} (a : T.Nonempty)
    (v : ∀ x ∈ S, f x ∈ T) (c : num T * h ≤ num S) :
    ∃ b ∈ T, h ≤ freq S f b :=
  select a (c.trans_eq (occurs S f v).symm)

omit [Fintype B] in
theorem rare {T : Finset B} (v : ∀ x ∈ S, f x ∈ T) (c : ∀ b ∈ T, freq S f b ≤ h) :
    num S ≤ num T*h := (occurs S f v).symm.trans_le (few c)

end QIso.Energy

