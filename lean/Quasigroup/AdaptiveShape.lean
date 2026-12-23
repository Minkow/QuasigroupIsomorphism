import Quasigroup.LocalTupleBudget
import Quasigroup.ProjectionBudget
import Quasigroup.TupleProduct

/-! Factor-specific supports may be minimized independently. A common
upper bound on the product of the resulting tuple counts follows from
the two projection sweeps. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.SmallIndex
open Matrix (SpecialLinearGroup)
open BlockTest BlockTest.Standard
attribute [local instance] naturalAction contra
universe u v w t r
variable {I : Type t} [Fintype I]

open PairedProjection
variable (K : I → Type u) [∀ i, Field (K i)] [∀ i, Finite (K i)]
  (N : I → Type v) [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]

abbrev Slot (i : I) (s : ℕ) := Tuple (ringChar (K i)) (K i) (N i) s
abbrev Shape (s : I → ℕ) := ∀ i, Slot K N i (s i)

omit [Fintype I] [∀ i, DecidableEq (N i)] in
theorem slot_card (i : I) (s : ℕ) :
    Nat.card (Slot K N i s) = (Nat.card (K i) ^ Fintype.card (N i))^(2*s) := by
  letI : Fact (ringChar (K i)).Prime := ⟨CharP.char_is_prime (K i) _⟩
  exact tuple_size _

omit [Fintype I] [∀ i, DecidableEq (N i)] in
theorem slot_finite (i : I) (s : ℕ) : Finite (Slot K N i s) := by
  letI : Fact (ringChar (K i)).Prime := ⟨CharP.char_is_prime (K i) _⟩
  exact tuple_finite _

omit [∀ i, DecidableEq (N i)] in
theorem shape_finite (s : I → ℕ) : Finite (Shape K N s) := by
  letI aux (i : I) := slot_finite K N i (s i)
  infer_instance

variable (P : Subgroup (ProductGroup K N))

def fits (i : I) (s : ℕ) :=
  ∃ y : Slot K N i s, ∀ a : SpecialLinearGroup (N i) (K i), a • y = y → a ∈ single P i

theorem individual {i : I} {Q : Subgroup (SpecialLinearGroup (N i) (K i))}
    (h : Good P i Q) : Q.index ≤ P.index := by
  refine (Subgroup.index_antitone h.le).trans ?_
  rw [single,Subgroup.index_comap]
  have a : P.relIndex (⊤ : Subgroup (ProductGroup K N)) ≠ 0 := by
    rw [Subgroup.relIndex_top_right]
    exact Subgroup.index_ne_zero_of_finite
  exact (Subgroup.relIndex_le_of_le_right le_top a).trans_eq (Subgroup.relIndex_top_right _)

variable (b : I → ℝ)
set_option exponentiation.threshold 700 in
theorem global_shape (nonneg : ∀ i, 0 ≤ b i) (large : ∀ i, 200*(1+b i) ≤ Fintype.card (N i))
    (idx : ∀ i, Real.logb (Nat.card (K i)) P.index ≤ b i*Fintype.card (N i)) :
    ∃ s : I → ℕ, (∀ i, fits K N P i (s i)) ∧ (∀ i, (s i : ℝ) ≤ 168*b i) ∧
      Nat.card (Shape K N s) ≤ P.index^672 := by
  obtain ⟨Q,good,prod⟩ := joint P
  have local_cost (i : I) : ∃ s : ℕ, (s : ℝ) ≤ 168*b i ∧
      Nat.card (Slot K N i s) ≤ (Q i).index^336 ∧ fits K N P i s := by
    letI : Fact (ringChar (K i)).Prime := ⟨CharP.char_is_prime (K i) _⟩
    simp only [slot_card]
    refine charged (ringChar (K i)) (nonneg i) (large i) (le_trans ?_ (idx i)) (good i).comm
    exact Real.logb_le_logb_of_le (by exact_mod_cast (Finite.one_lt_card (α := K i)))
      (by exact_mod_cast Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := Q i)))
      (by exact_mod_cast individual K N P (good i))
  choose s h using local_cost
  refine ⟨s,fun i => (h i).2.2,fun i => (h i).1,?_⟩
  rw [Shape,Nat.card_pi]
  refine (Finset.prod_le_prod' (fun i _ => (h i).2.1)).trans ?_
  rw [Finset.prod_pow,show (672:ℕ) = 2*336 from rfl,pow_mul]
  exact Nat.pow_le_pow_left prod 336

end QIso.SmallIndex
