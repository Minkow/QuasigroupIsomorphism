import Quasigroup.Reserve

/-! The intermediate-group estimate with the unused budget retained. -/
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

variable (h : Funded V b G e) {l : ℕ} {u₀ : ℝ}
    (cap : ∀ i, b i ≤ u₀*l) (ub : Fintype.card α ≤ 2^l) (pos : 0 ≤ u₀)
include h cap

theorem xi_bound : xi G ≤ 2*(u₀*l) := by
  letI : Nonempty α := ⟨V.H.present.choose⟩
  have d := (le_add_of_nonneg_right (show 0 ≤ average V e from
    mul_nonneg (by norm_num) (sum_nonneg fun x _ => h.nonneg _))).trans h.mass
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card α by positivity)
  have le := average_mono (V := V) (c := b) (e := fun _ => u₀*l) cap
  refine (d.trans le).trans_eq ?_
  rw [average,sum_const,card_univ,nsmul_eq_mul]
  ring

include ub pos

theorem log_order : bits G ≤ u₀*l^2 := by
  obtain ⟨Z,_,size,all⟩ := V.roots
  have small : Z.card ≤ l := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (Nat.le_mul_of_pos_right _ (card_pos.mpr V.H.present)).trans (size.trans ub)
  have t := (le_add_of_nonneg_right (sum_nonneg fun i _ => h.nonneg i)).trans (h.order Z all)
  refine t.trans ((sum_le_sum (g := fun _ => u₀*l) (fun i _ => cap i)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small)
    (by positivity : 0 ≤ u₀*l)).trans_eq (by ring)

theorem bounds {I : Type v} [Fintype I] {T : I → Type t} [∀ i, Group (T i)]
    [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
    (nonab : ∀ i, Diagonal.Nonabelian (T i)) (A : Subgroup G)
    (f : A →* (∀ i, T i)) (onto : Function.Surjective f) :
    bits G ≤ u₀*l^2 ∧ (∑ i, bits (T i)) ≤ xi G ∧ xi G ≤ 2*(u₀*l) :=
  ⟨h.log_order cap ub pos,section_bound nonab A f onto,h.xi_bound cap⟩

end Funded
end QIso.Glue.Family
