import Quasigroup.PrimeCutsUniform
import Quasigroup.PrimeCutsCertified
import Quasigroup.PrimeCutsRepresentation
import Quasigroup.PrimeCutsDirect
import Quasigroup.PrimeCutsPrimeList

/-! Starting with actual representations, a faithful finite action and an arbitrary colored position set. No bound on the number of zero-dimensional input rows is required for the branch count. The lifting step is proved over every finite field. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {d z L A H c t W : ℕ}
set_option maxHeartbeats 460000
open Short Schreier Glue Shifts Wiring.Copies
variable {G : Type u} [Group G] [Finite G] {I : Type u} [Fintype I]
  (p : I → ℕ) [∀ i, Fact (p i).Prime]
  {V : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
  [∀ i, FiniteDimensional (ZMod (p i)) (V i)]
  (ρ : ∀ i, G →* (V i ≃ₗ[ZMod (p i)] V i)) (T : Board G)
  (Y : Type v) [MulAction G Y] [Finite Y] [DecidableEq Y] [FaithfulSMul G Y]
  {K C n h : ℕ} {ε : ℝ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 950000

theorem matrices (facts : PrimitiveInput.{u} c)
    (par : Parameters c d z L (h+L^2)) (room : Space d z L (h+L^2) (scale L H))
    (distinct : Function.Injective p)
    (v : Nat.card (∀ i, V i) ≤ 2^(L*d))
    (old : IsSolvable (⨅ i, (ρ i).ker : Subgroup G))
    (mass : Nat.card (⨅ i, (ρ i).ker : Subgroup G) ≤ 2^(h*d^2))
    (y : Nat.card Y ≤ 2^(H*d)) (board_degree : T.degree ≤ 2^(H*d)) :
    Certified (inputs p ρ) T Y (Nat.card G).primeFactors d z L (h+L^2) (scale L H) (2^(H*d)) := by
  let D := inputs p ρ
  have a : volume D ≤ 2^(L*d) := (order p ρ).le.trans v
  have b : IsSolvable (start D) := by rw [common]; exact old
  have s : Nat.card (start D) ≤ 2^(h*d^2) := by rw [common]; exact mass
  have o : Nat.card G ≤ 2^((h+L^2)*d^2) := by
    rw [show (h+L^2)*d^2 = h*d^2+(L*d)*(L*d) by ring]
    exact size_bound a (dimension a) s
  have capG : Separation.Cap (Nat.card G).primeFactors (2^(H*d)) :=
    ⟨fun _ m => (Nat.mem_primeFactors.mp m).1,Nat.pow_pos (by decide)⟩
  apply accept T Y facts par room a o y capG (order_weight par o T board_degree)
  intro F
  exact feasible F a distinct b o par.order par.high par.separation par.ratio

theorem at_table_scale (facts : PrimitiveInput.{u} c)
    (setup : Uniform K C c L n ε) (lp : 0 < L)
    (distinct : Function.Injective p)
    (v : Nat.card (∀ i, V i) ≤ 2^(L*costLog n))
    (old : IsSolvable (⨅ i, (ρ i).ker : Subgroup G))
    (mass : Nat.card (⨅ i, (ρ i).ker : Subgroup G) ≤ 2^(h*costLog n^2))
    (y : Nat.card Y ≤ 2^(H*costLog n)) (board_degree : T.degree ≤ 2^(H*costLog n))
    (group_cost : h+L^2 ≤ envelope K C (tableZ n ε) (costLog n))
    (position_cost : scale L H ≤ envelope K C (tableZ n ε) (costLog n)) :
    Certified (inputs p ρ) T Y (Nat.card G).primeFactors (costLog n) (tableZ n ε) L
      (h+L^2) (scale L H) (2^(H*costLog n)) ∧
    ((2*L*costLog n^2/tableZ n ε:ℕ):ℝ) ≤
      16*(L:ℝ)*(Real.logb 2 n)^((2:ℝ)-ε) := by
  obtain ⟨par,r⟩ := setup.inputs _ _ (by positivity) group_cost position_cost
  exact ⟨matrices p ρ T Y facts par r distinct v old mass y board_degree,
    setup.exponent_bound⟩

end QIso.PrimeCuts

