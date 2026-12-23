import Quasigroup.PrimeTuple

/-! Assemble supports for independent direct factors acting jointly on points.
The fields may have unrelated characteristics. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.SmallIndex
open Matrix (SpecialLinearGroup)
open BlockTest BlockTest.Standard
attribute [local instance] naturalAction contra
universe u v w t r
variable {I : Type t} [Fintype I]

theorem together {H : I → Type u} [∀ i, Group (H i)]
    {Y : I → Type v} [∀ i, MulAction (H i) (Y i)]
    {X : Type w} [MulAction (∀ i, H i) X] (x : X)
    (each : ∀ i, ∃ y : Y i, ∀ a : H i, a • y = y → Pi.mulSingle i a • x = x) :
    ∃ y : ∀ i, Y i, ∀ g : ∀ i, H i, g • y = y → g • x = x := by
  choose y h using each
  refine ⟨y,fun g hg => ?_⟩
  exact Subgroup.pi_mem_of_mulSingle_mem (H := MulAction.stabilizer _ x) g
    (fun i => h i _ (congrFun hg i))

variable (K : I → Type u) [∀ i, Field (K i)] [∀ i, Finite (K i)]
  (N : I → Type v) [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)] (b : I → ℝ)

abbrev ProductGroup := ∀ i, SpecialLinearGroup (N i) (K i)
abbrev Deck := ∀ i, Tuple (ringChar (K i)) (K i) (N i) ⌊168*b i⌋₊

omit [∀ i, DecidableEq (N i)] in
theorem deck_finite : Finite (Deck K N b) := by
  letI aux (i : I) : Finite (Tuple (ringChar (K i)) (K i) (N i) ⌊168*b i⌋₊) := by
    letI : Fact (ringChar (K i)).Prime := ⟨CharP.char_is_prime (K i) _⟩
    exact tuple_finite _
  infer_instance

omit [∀ i, DecidableEq (N i)] in
theorem deck_size : Nat.card (Deck K N b) =
    ∏ i, (Nat.card (K i) ^ Fintype.card (N i)) ^ (2 * ⌊168*b i⌋₊) := by
  rw [Deck, Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  letI : Fact (ringChar (K i)).Prime := ⟨CharP.char_is_prime (K i) _⟩
  exact tuple_size _

theorem deck_arity (nonneg : ∀ i, 0 ≤ b i) :
    (↑(∑ i, 2 * ⌊168*b i⌋₊ : ℕ) : ℝ) ≤ 336 * ∑ i, b i := by
  rw [Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  push_cast
  linarith [Nat.floor_le (show 0 ≤ 168*b i by have := nonneg i; positivity)]

theorem product_support {X : Type w} [Finite X] [MulAction (ProductGroup K N) X] (x : X)
    (nonneg : ∀ i, 0 ≤ b i) (large : ∀ i, 200*(1+b i) ≤ Fintype.card (N i))
    (idx : ∀ i, Real.logb (Nat.card (K i)) (Nat.card X) ≤ b i*Fintype.card (N i)) :
    ∃ w : Deck K N b, ∀ g : ProductGroup K N, g • w = w → g • x = x := by
  refine together x fun i => ?_
  letI : Fact (ringChar (K i)).Prime := ⟨CharP.char_is_prime (K i) _⟩
  letI := MulAction.compHom X
    (MonoidHom.mulSingle (fun j => SpecialLinearGroup (N j) (K j)) i)
  exact point_tuple (K := K i) (N := N i) (ringChar (K i)) x
    (nonneg i) (large i) (idx i)

end QIso.SmallIndex
