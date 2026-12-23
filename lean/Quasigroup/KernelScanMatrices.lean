import Quasigroup.KernelScanAttached
import Quasigroup.RootScanScale

/-! A single exponent window for the computed domain, generators of the relevant kernels, the actual depth, and the subsequent color comparison. -/
set_option autoImplicit false
namespace QIso.KernelScan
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
  (O : Deck I)
  {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y] (U : List Y)
  {K C n h H : ℕ} {ε : ℝ}
open RootScan Isolation Separation Carry Wiring ExplicitPosition
open Short Schreier Glue Shifts Wiring.Copies
variable (T : Board G)
include gen
theorem from_matrices (law : PrimitiveInput.{u} c) (s : Setup K C c L n ε)
    (lp : 0 < L) (distinct : Function.Injective p)
    (vol : Nat.card (∀ i, V i) ≤ 2^(L*costLog n))
    (old : IsSolvable (⨅ i, (ρ i).ker : Subgroup G))
    (small : Nat.card (⨅ i, (ρ i).ker : Subgroup G) ≤ 2^(h*costLog n^2))
    (base : Sims.Base (⊤ : Subgroup G) U)
    (deg : Nat.card Y ≤ 2^(H*costLog n)) (boardSize : T.degree ≤ 2^(H*costLog n))
    (group_cost : h+L^2 ≤ envelope K C (tableZ n ε) (costLog n))
    (position_cost : scale L H ≤ envelope K C (tableZ n ε) (costLog n)) :
    let d := costLog n
    let z := tableZ n ε
    let R := solve (inputs p ρ) A S gen O U (2^(H*d)) d z L (h+L^2)
      s.localRoom law ((PrimeCuts.order p ρ).le.trans vol) base deg
    Attached (inputs p ρ) S U T d z L (h+L^2) H R ∧
      ((2*L*d^2/z:ℕ):ℝ) ≤ 16*(L:ℝ)*(Real.logb 2 n)^((2:ℝ)-ε) := by
  rw [←common p ρ] at old small
  obtain ⟨par,w⟩ := s.budget.inputs _ _ (by positivity) group_cost position_cost
  have a := (PrimeCuts.order p ρ).le.trans vol
  have size : Nat.card G ≤ 2^((h+L^2)*costLog n^2) := by
    rw [show (h+L^2)*costLog n^2 = h*costLog n^2+(L*costLog n)*(L*costLog n) by ring]
    exact size_bound a (dimension a) small
  exact ⟨attached s.localRoom law (inputs p ρ) A S gen a O U base par distinct old size
    T deg boardSize w,s.budget.exponent_bound⟩

end QIso.KernelScan

