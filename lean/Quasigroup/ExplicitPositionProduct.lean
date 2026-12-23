import Quasigroup.ExplicitPositionLinear

/-! The product of special linear groups acts on arbitrary positions. No permission to change coordinates independently is required of a later residual subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ExplicitPosition
open Carry Wiring Wiring.Copies Short Schreier Glue
universe u v w z t r l
variable {I : Type v} {A : I → Axis.{u}} {H : I → Type w} [∀ i, Group (H i)]
    {C : Type w} [Group C] {X : Type z} {Z : Type t} {d a s : ℕ}
attribute [local instance] DiagonalAction.onPoints DiagonalAction.enumeration
open BlockTest BlockTest.Standard
attribute [local instance] naturalAction contra
namespace Linear
variable (K : I → Type u) [∀ i, Field (K i)] [∀ i, Finite (K i)]
    (N : I → Type r) [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]
    [Fintype I] [Finite X] [MulAction (SmallIndex.ProductGroup K N) X] (b : I → ℝ)

def axes (i : I) := space (K i) (N i)

omit [∀ i, DecidableEq (N i)] in
theorem total :
    Nat.card (Wiring.Tuple (axes K N)) = ∏ i, Nat.card (K i) ^ Fintype.card (N i) := by
  rw [Wiring.Tuple,Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ => size _ _

structure Range (a n : ℕ) : Prop where
  nonneg : ∀ i, 0 ≤ b i
  rank : ∀ i, 200*(1+b i) ≤ Fintype.card (N i)
  index : ∀ i, Real.logb (Nat.card (K i)) n ≤ b i*Fintype.card (N i)
  arity : ∀ i, ⌊168*b i⌋₊ ≤ a+1

def model (h : Range K N b a (Nat.card X)) :
    Model (SmallIndex.ProductGroup K N) X (axes K N) a := by
  refine factors (H := fun i => Matrix.SpecialLinearGroup (N i) (K i))
    (fun i => action (K i) (N i)) (fun i => injective _ _)
    _ h.arity ?_
  intro x i
  letI := along (fun i => Matrix.SpecialLinearGroup (N i) (K i)) X i
  exact supported (K i) (N i) x (h.nonneg i) (h.rank i) (h.index i)

omit [∀ i, DecidableEq (N i)] in
theorem budget (h : FlagRun.Room d (FlagRun.size d))
    (v : ∏ i, Nat.card (K i) ^ Fintype.card (N i) ≤ 2^d)
    (cnt : (Fintype.card I:ℝ) ≤ (d:ℝ)^FlagRun.σ)
    (prime : Real.logb 2 (∏ p ∈ Finset.univ.image (fun i => ringChar (K i)), p : ℕ) ≤
      (d:ℝ)^FlagRun.σ) (ar : a+1 ≤ FlagRun.size d) :
    Budget (axes K N) a d :=
  ⟨h,(total K N).trans_le v,cnt,prime,ar⟩

end Linear

end QIso.ExplicitPosition

