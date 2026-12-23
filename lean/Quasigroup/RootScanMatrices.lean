import Quasigroup.RootScanScale

/-! Start directly with linear representations and vector tables. The executable part ends at the common restriction and its ambient generators. -/
set_option autoImplicit false
namespace QIso.RootScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
open FlagScan Finest
open SmallMove PrimeCuts
variable {G : Type u} [Group G] [Finite G] {c d z L : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000

universe v
variable {I : Type u} [Fintype I] (p : I → ℕ) [∀ i, Fact (p i).Prime]
  {V : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
  [∀ i, FiniteDimensional (ZMod (p i)) (V i)]
  (ρ : ∀ i, G →* (V i ≃ₗ[ZMod (p i)] V i)) (A : ∀ i, Deck (V i))
  (S : List G) (gen : groupOf S = ⊤)
  (order : List I) (all : ∀ i, i ∈ order) (unique : order.Nodup)
  {Y : Type v} [MulAction G Y] [DecidableEq Y] (U : List Y) (m : ℕ)
  {K C n h H : ℕ} {ε : ℝ}
open Isolation Separation Carry Wiring ExplicitPosition
open Short Schreier Glue Shifts Wiring.Copies

def matrices (d z L : ℕ) (r : Room c L d z) (law : PrimitiveInput.{u} c)
    (v : Nat.card (∀ i, V i) ≤ 2^(L*d)) :=
  compute (inputs p ρ) A S gen order U m d z L r law ((PrimeCuts.order p ρ).le.trans v)

variable [Finite Y] (T : Board G)

include gen all unique
theorem from_matrices (law : PrimitiveInput.{u} c) (s : Setup K C c L n ε)
    (lp : 0 < L) (distinct : Function.Injective p)
    (vol : Nat.card (∀ i, V i) ≤ 2^(L*costLog n))
    (old : IsSolvable (⨅ i, (ρ i).ker : Subgroup G))
    (small : Nat.card (⨅ i, (ρ i).ker : Subgroup G) ≤ 2^(h*costLog n^2))
    (base : Sims.Base (⊤ : Subgroup G) U)
    (deg : Nat.card Y ≤ 2^(H*costLog n)) (boardSize : T.degree ≤ 2^(H*costLog n))
    (group_cost : h+L^2 ≤ envelope K C (tableZ n ε) (costLog n))
    (position_cost : scale L H ≤ envelope K C (tableZ n ε) (costLog n)) :
    Linked (inputs p ρ) A S gen order U T (h+L^2) H s.localRoom law
      ((PrimeCuts.order p ρ).le.trans vol) ∧
      ((2*L*costLog n^2/tableZ n ε:ℕ):ℝ) ≤
        16*(L:ℝ)*(Real.logb 2 n)^((2:ℝ)-ε) := by
  rw [←common p ρ] at old small
  exact at_scale (inputs p ρ) A law S gen order all unique U T s lp
    _ distinct old small base deg boardSize group_cost position_cost

end QIso.RootScan

