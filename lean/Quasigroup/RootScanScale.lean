import Quasigroup.RootScanLinked

/-! A single exponent suffices simultaneously for local construction, the joint traversal, and the permitted growth of the order and position parameters. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.RootScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
open FlagScan Finest
open SmallMove PrimeCuts
variable {G : Type u} [Group G] [Finite G] {c d z L : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000

variable {I : Type u} [Fintype I] (D : I → Input G) (A : ∀ i, Deck (D i).V)
open Isolation
open Separation Carry Wiring ExplicitPosition
open Short Schreier Glue Shifts Wiring.Copies
variable {B H : ℕ} (r : Room c L d z) (law : PrimitiveInput.{u} c)
    (P : Parameters c d z L B)
    (S : List G) (gen : groupOf S = ⊤) (mass : PrimeCuts.volume D ≤ 2^(L*d))
    (order : List I) (all : ∀ i, i ∈ order) (unique : order.Nodup)
universe v
variable {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y] (U : List Y) (m : ℕ)
    (T : Board G) (size : Nat.card G ≤ 2^(B*d^2))
open Filter
variable {K C n h : ℕ} {ε : ℝ}

structure Setup (K C c L n : ℕ) (ε : ℝ) : Prop where
  budget : PrimeCuts.Uniform K C c L n ε
  localRoom : Room c L (costLog n) (tableZ n ε)

theorem eventually_setup (K C c L : ℕ) (pos : 0 < L) (e : 0 < ε) (small : ε < margin C) :
    ∀ᶠ n : ℕ in atTop, Setup K C c L n ε := by
  filter_upwards [PrimeCuts.uniform K C c L pos e small,eventually_room c L pos e small]
    with n a b using ⟨a,b.1⟩

theorem reciprocal (C : ℕ) :
    ∃ h : ℕ, 0 < h ∧ ∀ (K c L : ℕ), 0 < L →
      ∀ᶠ n : ℕ in atTop, Setup K C c L n (h:ℝ)⁻¹ := by
  obtain ⟨h,p,s⟩ := PrimeCuts.choose C
  exact ⟨h,p,fun K c L lp => eventually_setup K C c L lp (by positivity) s⟩

include law gen all unique in
theorem at_scale (s : Setup K C c L n ε) (lp : 0 < L)
    (vol : PrimeCuts.volume D ≤ 2^(L*costLog n))
    (distinct : Function.Injective (fun i => (D i).p)) (sol : IsSolvable (start D))
    (small : Nat.card (start D) ≤ 2^(h*costLog n^2))
    (base : Sims.Base (⊤ : Subgroup G) U)
    (deg : Nat.card Y ≤ 2^(H*costLog n)) (boardSize : T.degree ≤ 2^(H*costLog n))
    (group_cost : h+L^2 ≤ envelope K C (tableZ n ε) (costLog n))
    (position_cost : scale L H ≤ envelope K C (tableZ n ε) (costLog n)) :
    Linked D A S gen order U T (h+L^2) H s.localRoom law vol ∧
      ((2*L*costLog n^2/tableZ n ε:ℕ):ℝ) ≤
        16*(L:ℝ)*(Real.logb 2 n)^((2:ℝ)-ε) := by
  obtain ⟨par,w⟩ := s.budget.inputs _ _ (by positivity) group_cost position_cost
  have size : Nat.card G ≤ 2^((h+L^2)*costLog n^2) := by
    rw [show (h+L^2)*costLog n^2 = h*costLog n^2+(L*costLog n)*(L*costLog n) by ring]
    exact size_bound vol (dimension vol) small
  exact ⟨linked D A s.localRoom law par S gen vol order all unique U T size
    base deg boardSize distinct sol w,s.budget.exponent_bound⟩

end QIso.RootScan

