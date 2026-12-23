import Quasigroup.BlockCommutator
import Quasigroup.PrimeTuple

/-! Give a small-index estimate to a supergroup Q whose commutators
lie in P. The search tests actual supports for P. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.SmallIndex
open BlockTest Finset
open Matrix (SpecialLinearGroup)
universe u v w
variable {K : Type u} [Field K] {N : Type v} [Fintype N] [DecidableEq N]
    {P Q : Subgroup (SpecialLinearGroup N K)}

theorem floor_cost {q h n s : ℕ} (base : 1 < q) (pos : 0 < h)
    (small : (s : ℝ) * n ≤ 168*Real.logb q h) :
    (q^n)^(2*s) ≤ h^336 := by
  have d : (1:ℝ) < q := by exact_mod_cast base
  have e : ((q:ℝ)^n)^(2*s) ≤ (h:ℝ)^336 := by
    apply (Real.logb_le_logb d (by positivity) (by positivity)).mp
    rw [Real.logb_pow,Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one d]
    push_cast
    nlinarith
  exact_mod_cast e

open BlockTest.Standard
attribute [local instance] naturalAction contra

variable [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p]

omit [Finite K] in
theorem block_tuple (B : Block P) :
    ∃ w : Tuple p K N B.s, ∀ g : SpecialLinearGroup N K, g • w = w → g ∈ P := by
  obtain ⟨ψ,one⟩ := coordinate p K
  refine ⟨(B.vectors,encode ψ ∘ B.forms),fun g hg => B.stabilizer ?_ ?_⟩
  · exact fun j => congrFun (congrArg Prod.fst hg) j
  exact fun j => (sl_encode_fixed one _ g).mp (congrFun (congrArg Prod.snd hg) j)

theorem charged {b : ℝ} (nonneg : 0 ≤ b) (large : 200*(1+b) ≤ Fintype.card N)
    (idx : Real.logb (Nat.card K) Q.index ≤ b*Fintype.card N)
    (comm : ∀ a ∈ Q, ∀ c ∈ Q, ⁅a,c⁆ ∈ P) :
    ∃ s : ℕ, (s : ℝ) ≤ 168*b ∧ (Nat.card K ^ Fintype.card N)^(2*s) ≤ Q.index^336 ∧
      ∃ w : Tuple p K N s, ∀ g : SpecialLinearGroup N K, g • w = w → g ∈ P := by
  let n := Fintype.card N
  let a := Real.logb (Nat.card K) Q.index / n
  have hn : (0:ℝ) < n := by unfold n; linarith
  have hq := Finite.one_lt_card (α := K)
  have h := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := Q))
  have nn : 0 ≤ a := div_nonneg
    (Real.logb_nonneg (by exact_mod_cast hq) (by exact_mod_cast h)) hn.le
  have ab : a ≤ b := (div_le_iff₀ hn).mpr idx
  have eq : Real.logb (Nat.card K) Q.index = a*n := (div_mul_cancel₀ _ hn.ne').symm
  obtain ⟨B,hs⟩ := smaller nn (by linarith) eq.le comm
  refine ⟨B.s,by linarith,floor_cost hq h ?_,block_tuple p B⟩
  rw [eq,←mul_assoc]
  exact mul_le_mul_of_nonneg_right hs hn.le

end QIso.SmallIndex
