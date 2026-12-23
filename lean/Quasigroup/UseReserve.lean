import Quasigroup.Reserve

/-! Advancing past a whole subproblem at once. At the time the
coarse child returns, the budget of the fine child is still available. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Finset Active Factors
universe u v w t
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {a n : ℕ}
    {K : V.Names → Type v} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {A : V.Groups a K}

variable {G : Type w} [Group G] [Finite G] {H : Type t} [Group H] [Finite H]
    {b c d e : V.Names → ℝ}
namespace Funded

theorem cost (q : H →* G) :
    bits H ≤ bits q.ker + bits G := by
  have h := bits_extension q.rangeRestrict q.rangeRestrict_surjective
  rw [MonoidHom.ker_rangeRestrict] at h
  exact h.trans_le (add_le_add le_rfl (bits_mono _ q.range.subtype_injective))

theorem spend [Subsingleton (K V.zero)] (h : Funded V b G (stock K+e)) (nn : ∀ i, 0 ≤ e i)
    (r : Maintains A) (enough : 3 ≤ a)
    (f : H →* G) (embed : f.ker →* A.kernel) (inj : Function.Injective embed) :
    Funded V b H e := by
  refine ⟨nn,?_,?_⟩
  · have a₀ : (Fintype.card α:ℝ)*xi f.ker ≤ average V (stock K) :=
      (mul_le_mul_of_nonneg_left (xi_injective _ inj) (by positivity)).trans (r.mass enough)
    have a₁ := h.mass
    rw [average_add] at a₁
    have a₂ := mul_le_mul_of_nonneg_left (xi_le_extension f)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card α))
    linarith
  intro Z roots
  have a₀ : bits f.ker ≤ bits A.kernel :=
    Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr Nat.card_pos)
      (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ inj))
  have a₁ := h.order Z roots
  simp only [Pi.add_apply,sum_add_distrib] at a₁
  have a₂ : bits f.ker ≤ ∑ i ∈ Z, stock K i := a₀.trans (root_bits r enough roots)
  linarith [cost f]

variable {B : Type*} [Group B] {π : H →* G} {D : Extension K π}
    {U : Subgroup H} {σ : G →* B}

theorem paid [Subsingleton (K V.zero)] (h : Funded V b σ.ker (stock K+e))
    (nn : ∀ i, 0 ≤ e i) (r : Maintains A) (enough : 3 ≤ a) (m : D.TrueKernel U A) :
    Funded V b (after σ π U) e :=
  h.spend nn r enough (forget σ π U) (m.iso σ).toMonoidHom (m.iso σ).injective

theorem completed [Subsingleton (K V.zero)] (h : Funded V b σ.ker (stock K))
    (r : Maintains A) (enough : 3 ≤ a) (m : D.TrueKernel U A) :
    Funded V b (after σ π U) 0 :=
  (show Funded V b σ.ker (stock K+0) by rwa [add_zero]).paid
    (fun _ => le_rfl) r enough m

end Funded
end QIso.Glue.Family
