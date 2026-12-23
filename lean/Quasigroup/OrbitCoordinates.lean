import Quasigroup.SelectionBudget

/-! The positive branch of Theorem F, including the two direction
tables, the maximum minimizing space, (F13), (F14) and (F16). -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Rank FSize Probe Entropy Window
universe u v
variable {α : Type u} [Fintype α] {Ω : Type v} [DecidableEq Ω] [Fintype Ω]
    {P : Table α} {A : Finset Ω} {s C M k h : ℕ}
    {G : OrbitData P Ω C M} (vy : VeblenYoung.{v})

structure Layout (G : OrbitData P Ω C M) (A : Finset Ω) (s k h : ℕ)
    (vy : VeblenYoung.{v}) where
  U : Completion G A s k h
  seeds : U.F.Seeds
  fit : 400*words (p h C) s + 10 ≤ joint (p h C) s
  hs : 2 ≤ words (p h C) s
  prime : ℕ
  hp : prime.Prime
  dvd : prime ∣ seeds.frame.q
  order : seeds.frame.q < 2*C^3
  gap : (seeds.law vy (by decide) fit hs).gap ≤ gapCap h C
  selected : Words.Selection (seeds.alphabet vy (by decide) fit hs hp dvd)
    (seeds.rayName vy (by decide)) ((U.D.onPart (U.D.inject k U.start)).cut U.B).active U.F.label A.card C

namespace Completion
variable (U : Completion G A s k h)

include U in
theorem layout (hc : 2 ≤ C) (size : 1000000*(p h C)^3 ≤ s)
    (enough : 2^60 * wordCost h C ≤ words (p h C) s) :
    ∃ L : Layout G A s k h vy, L.U = U := by
  obtain ⟨fit,hs,deep⟩ := ready size
  obtain ⟨S⟩ := U.F.pick_seeds (by decide)
  have wide : 10 ≤ 64 := by decide
  let W := S.world vy wide
  obtain ⟨l,hl,dvd⟩ := W.prime_exists
  have cap := S.order_bound vy wide deep U.line
  have lt := (Nat.le_of_dvd (Nat.zero_lt_of_lt W.order) dvd).trans cap.le
  obtain ⟨lo,up⟩ := U.direction_count
  have gap := S.deficit vy wide fit hs hc lo U.pairs
  have budget := budget_mono hl.pos lt gap
  have length := (Nat.mul_le_mul_left (2^60) budget).trans enough
  have hm := card_pos.mpr (show A.Nonempty from ⟨_,U.start.property⟩)
  obtain ⟨T⟩ := S.select vy wide fit hs hl dvd hc hm U.live deep U.line up length
  exact ⟨⟨U,S,fit,hs,l,hl,dvd,cap,gap,T⟩,rfl⟩

end Completion

theorem OrbitData.coordinates (G : OrbitData P Ω C M) {δ : ℝ}
    {other : Provisional A (b (10*tupleLength δ^2) C) C}
    (hc : 10 ≤ C) (ha : 0 < δ) (marker : (Fintype.card α : ℝ)^δ ≤ A.card)
    (size : 1000000*(p (10*tupleLength δ^2) C)^3 ≤ s)
    (big : (C*s)^(100*s) ≤ A.card)
    (enough : 2^60 * wordCost (10*tupleLength δ^2) C ≤ words (p (10*tupleLength δ^2) C) s)
    (all : G.Allows A s (tupleLength δ) (b (10*tupleLength δ^2) C) other) :
    ∃ L : Layout G A s (tupleLength δ) (10*tupleLength δ^2) vy, L.U.other = other := by
  obtain ⟨U,e⟩ := G.complete_geometry hc ha marker size big all
  obtain ⟨L,rfl⟩ := U.layout vy (by omega) size enough
  exact ⟨L,e⟩

end QIso.Geometry
