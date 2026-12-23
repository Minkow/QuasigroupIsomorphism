import Quasigroup.ProductBudget

/-! From the orbit rows and the one-variable test to a large
component with short seed contractions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Rank FSize
universe u v
variable {α : Type u} [Fintype α] {Ω : Type v} [DecidableEq Ω] [Fintype Ω]
    {P : Table α} {A : Finset Ω} {s C M k : ℕ} {D : Stable A s}

abbrev Stable.inject (D : Stable A s) (k : ℕ) (x : ↥A) :=
  inclusion (D.ambient.part (2*k) x)

theorem OrbitRows.component (H : OrbitRows P D C M)
    (hc : 2 ≤ C) (room : 2*k ≤ s/5) (hk : 1 ≤ k)
    (big : (C*s)^(100*s) ≤ A.card) (limit : A.card*Fintype.card Ω ≤ A.card^k)
    (bounded : D.Bounded C) (test : D.ambient.NeighborTest k C) :
    ∃ x : ↥A, A.card ≤ C^2*Fintype.card ↥(D.ambient.part (2*k) x) ∧
      (D.onPart (D.inject k x)).SeedLines (10*k^2) := by
  haveI : Nonempty Ω := ⟨H.root⟩
  rw [← Fintype.card_coe] at big limit ⊢
  obtain ⟨pos,loss,_,_⟩ := product_slack hc (by omega) (by omega : k ≤ s) big
  obtain ⟨first,second⟩ := collision_limits hc (by omega) (by omega : k ≤ s) big
    Fintype.card_pos limit
  have tiny : D.ambient.Thin (C^2) := by
    intro a
    have lo := Stable.small_span (Nat.div_le_self s 5) (S := {a}) bounded
      (by rw [card_singleton]; omega)
    rwa [card_singleton] at lo
  have small (T : Finset (↥A)) (len : T.card < k) : Prefix.tally (D.ambient.Has T) ≤ C^k :=
    (Stable.small_span _ bounded (by omega)).trans (Nat.pow_le_pow_right (by omega) len)
  have recover := H.recovery room
  obtain ⟨x,y,edge⟩ := first_neighbor recover tiny pos small loss first
  have many := test.rich
  have c := crowded recover tiny many second
  have a : ∃ v, D.ambient.Neighbor (2*k) x v := ⟨y,edge⟩
  refine ⟨x,?_,part_seed c a⟩
  rw [Fintype.card_coe (D.ambient.part (2*k) x)]
  exact component_size many a

theorem OrbitRows.select_component (H : OrbitRows P D C M) {δ : ℝ}
    (hc : 2 ≤ C) (ha : 0 < δ) (marker : (Fintype.card α : ℝ)^δ ≤ A.card)
    (size : 1000000*(p (10*tupleLength δ^2) C)^3 ≤ s)
    (big : (C*s)^(100*s) ≤ A.card) (bounded : D.Bounded C)
    (test : D.ambient.NeighborTest (tupleLength δ) C) :
    ∃ x : ↥A, A.card ≤ C^2*Fintype.card ↥(D.ambient.part (2*tupleLength δ) x) ∧
      (D.onPart (D.inject (tupleLength δ) x)).SeedLines (10*tupleLength δ^2) := by
  haveI : Nonempty Ω := ⟨H.root⟩
  have eq := Fintype.card_le_of_surjective H.index H.onto
  have hk : 1 ≤ tupleLength δ := by unfold tupleLength; omega
  have k2 := Nat.le_self_pow (by decide : 2 ≠ 0) (tupleLength δ)
  obtain ⟨_,base,_,wide⟩ := scale (10*tupleLength δ^2) C
  have hs := stages (10*tupleLength δ^2) C
  obtain ⟨_,ts,_⟩ := large (by omega) size
  have pos : 0 < A.card := (pow_pos (Nat.mul_pos (by omega : 0 < C)
    (by omega : 0 < s)) _).trans_le big
  exact H.component hc (by omega) hk big ((Nat.mul_le_mul_left _ eq).trans
    (tuple_limit ha (Fintype.card_pos.trans_le eq) pos marker)) bounded test

end QIso.Geometry
