import Quasigroup.TreeMass

/-! An invariant local to a recursive call. At entry, count the
present base kernel together with the entire remaining active group.
Each coordinate keeps its initial budget. -/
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

def stock (K : V.Names → Type v) [∀ i, Group (K i)] (i : V.Names) := bits (K i)

def average (V : Family P) (b : V.Names → ℝ) := 2 * ∑ x, b (V.label x)

structure Funded (V : Family P) (b : V.Names → ℝ) (G : Type w) [Group G] [Finite G]
    (e : V.Names → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ e i
  mass : (Fintype.card α:ℝ) * xi G + average V e ≤ average V b
  order : ∀ Z, (∀ i, V.implies Z i) → bits G + ∑ i ∈ Z, e i ≤ ∑ i ∈ Z, b i

theorem average_mono (le : c ≤ e) : average V c ≤ average V e :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => le _) (by norm_num)

theorem average_add : average V (e+c) = average V e + average V c := by
  simp only [average,Pi.add_apply,sum_add_distrib,mul_add]

namespace Funded

theorem start [Subsingleton G] (nn : ∀ i, 0 ≤ b i) : Funded V b G b := by
  refine ⟨nn,?_,?_⟩
  · rw [xi_abelian (G := G) (fun _ _ => Subsingleton.elim _ _),mul_zero,zero_add]
  intro Z _
  rw [show bits G = 0 by simp [bits],zero_add]

variable (h : Funded V b G e)
include h

theorem reduce (nn : ∀ i, 0 ≤ c i) (le : c ≤ e) : Funded V b G c :=
  ⟨nn,(add_le_add le_rfl (average_mono le)).trans h.mass,
    fun Z r => (add_le_add le_rfl (sum_le_sum (fun i _ => le i))).trans (h.order Z r)⟩

theorem relax (hb : b ≤ d) : Funded V d G e :=
  ⟨h.nonneg,h.mass.trans (average_mono hb),
    fun Z r => (h.order Z r).trans (sum_le_sum fun i _ => hb i)⟩

theorem restrict (f : H →* G) (inj : Function.Injective f) : Funded V b H e := by
  refine ⟨h.nonneg,?_,fun Z r => (add_le_add ?_ le_rfl).trans (h.order Z r)⟩
  · exact (add_le_add (mul_le_mul_of_nonneg_left (xi_injective f inj)
      (by positivity)) le_rfl).trans h.mass
  exact Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ inj))

theorem quotient (f : G →* H) (onto : Function.Surjective f) : Funded V b H e := by
  refine ⟨h.nonneg,?_,fun Z r => (add_le_add ?_ le_rfl).trans (h.order Z r)⟩
  · exact (add_le_add (mul_le_mul_of_nonneg_left (xi_quotient f onto)
      (by positivity)) le_rfl).trans h.mass
  exact Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_surjective _ onto))

end Funded
end QIso.Glue.Family
