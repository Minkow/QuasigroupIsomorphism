import Quasigroup.OneCovector
import Mathlib.GroupTheory.GroupAction.Basic

/-! A single uniform shape, padded with zeros. The number of
covector slots does not have a field-degree multiplier. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.SmallIndex
open Module LinearMap
open Matrix (SpecialLinearGroup)
universe u v w t
variable {K : Type u} [Field K] {N : Type v} [Fintype N] [DecidableEq N]
    {P : Subgroup (SpecialLinearGroup N K)}

open BlockTest BlockTest.Standard
attribute [local instance] naturalAction contra
variable {p : ℕ} [Fact p.Prime]

abbrev Tuple (p : ℕ) (K N : Type*) [Field K] (s : ℕ) :=
  (Fin s → N → K) × (Fin s → Covector p (N → K))

def pad {V : Type*} [Zero V] {s : ℕ} (t : ℕ) (v : Fin s → V) (j : Fin t) :=
  if h : j.val < s then v ⟨j,h⟩ else 0

theorem unpad {V : Type*} [Zero V] {s t : ℕ} (v : Fin s → V) (le : s ≤ t) (i : Fin s) :
    pad t v (Fin.castLE le i) = v i := dif_pos i.isLt

variable [Finite K] [CharP K p]

omit [DecidableEq N] in
theorem tuple_size (s : ℕ) : Nat.card (Tuple p K N s) =
    (Nat.card K ^ Fintype.card N) ^ (2*s) := by
  letI := prime p K (N → K)
  simp only [Tuple,Nat.card_prod,Nat.card_fun,Nat.card_fin,Covector,characters p (N → K),
    Nat.card_eq_fintype_card (α := N),two_mul,pow_add]

omit [DecidableEq N] [CharP K p] in
theorem tuple_finite (s : ℕ) : Finite (Tuple p K N s) := by
  letI : Finite (Covector p (N → K)) := finite_homs _ _
  infer_instance

variable {b : ℝ}

theorem tuple_support (p : ℕ) [Fact p.Prime] [CharP K p] (P : Subgroup (SpecialLinearGroup N K))
    (nonneg : 0 ≤ b) (large : 200*(1+b) ≤ Fintype.card N)
    (idx : Real.logb (Nat.card K) P.index ≤ b*Fintype.card N) :
    ∃ w : Tuple p K N ⌊168*b⌋₊, ∀ g : SpecialLinearGroup N K, g • w = w → g ∈ P := by
  obtain ⟨s,h,v,f,t⟩ := short_support P nonneg large idx
  obtain ⟨ψ,one⟩ := coordinate p K
  have le : s ≤ ⌊168*b⌋₊ := Nat.le_floor h
  refine ⟨(pad _ v,pad _ (encode ψ ∘ f)),fun g hg => t g ?_ ?_⟩
  · intro i
    have a := congrFun (congrArg Prod.fst hg) (Fin.castLE le i)
    change g • pad _ v _ = pad _ v _ at a
    rw [unpad] at a
    exact a
  intro i
  have a := congrFun (congrArg Prod.snd hg) (Fin.castLE le i)
  change g • pad _ (encode ψ ∘ f) _ = pad _ (encode ψ ∘ f) _ at a
  rw [unpad] at a
  exact (sl_encode_fixed one _ g).mp a

theorem point_tuple (p : ℕ) [Fact p.Prime] [CharP K p] {X : Type w} [Finite X]
    [MulAction (SpecialLinearGroup N K) X] (x : X)
    (nonneg : 0 ≤ b) (large : 200*(1+b) ≤ Fintype.card N)
    (idx : Real.logb (Nat.card K) (Nat.card X) ≤ b*Fintype.card N) :
    ∃ w : Tuple p K N ⌊168*b⌋₊, ∀ g : SpecialLinearGroup N K, g • w = w → g • x = x := by
  let G := SpecialLinearGroup N K
  have size : (MulAction.stabilizer G x).index ≤ Nat.card X := by
    rw [Subgroup.index_eq_card,←Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G x)]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have pos : 0 < (MulAction.stabilizer G x).index :=
    Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  refine tuple_support p (MulAction.stabilizer G x) nonneg large (le_trans ?_ idx)
  exact Real.logb_le_logb_of_le (by exact_mod_cast (Finite.one_lt_card (α := K)))
    (by exact_mod_cast pos) (by exact_mod_cast size)

end QIso.SmallIndex
