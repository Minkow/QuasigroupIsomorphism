import Supplement.Orders.Powers

/-!
# Two intrinsic size tests on the central quotient

One test uses only the lower bound on the module dimension. The
other uses a single element and counts all lifts of its powers.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Moving
universe v

def OrderTest (T : Type v) [Group T] : Prop :=
  Nat.card T ≤ 2^683 ∨ ∃ t : T, Nat.card T ≤ (orderOf t)^19

theorem OrderTest.transport {T U : Type v} [Group T] [Group U]
    (h : OrderTest T) (e : T ≃* U) : OrderTest U := by
  unfold OrderTest
  rw [←Nat.card_congr e.toEquiv]
  rcases h with l|⟨t,d⟩
  · exact Or.inl l
  right
  exact ⟨e t,by rwa [MulEquiv.orderOf_eq]⟩

variable {G D V : Type v} [Group G] [Field D] [AddCommGroup V] [Module D V] [Finite V]
  [Finite D] {ρ : G →* AddAut V}

theorem Orders.small {k a b d n : ℕ} (l : a ≤ 2^k) (m : b ≤ d) (q : 2 ≤ d)
    (hi : k+1 ≤ n) : a*b ≤ d^n := by
  have h := Nat.mul_le_mul (l.trans (Nat.pow_le_pow_left q k)) m
  rw [←pow_succ] at h
  exact h.trans (Nat.pow_le_pow_right (by omega) hi)

theorem OrderTest.bound [Finite G] [Nontrivial V] (h : OrderTest (G ⧸ center G))
    (faith : Function.Injective ρ) (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (d : Dense ρ D) (dim : 35 < finrank D V) : Nat.card G ≤ Nat.card V ^ 19 := by
  rw [card_eq_card_quotient_mul_card_subgroup (center G)]
  rcases h with small|⟨t,u⟩
  · letI : FiniteDimensional D V := Module.Finite.of_finite
    choose c h using fun z : center G => PolarModel.central_scalar d z.property
    have inj : Function.Injective c := by
      intro x y e
      exact Subtype.ext (faith (AddEquiv.ext fun v => by rw [h,h,e]))
    rw [Module.natCard_eq_pow_finrank (K := D) (V := V),←pow_mul]
    exact Orders.small (k := 683) small (Nat.card_le_card_of_injective c inj)
      Finite.one_lt_card (by omega)
  apply le_trans _ (Nat.pow_le_pow_left (Orders.projective_element faith lin d t) 19)
  rw [mul_pow]
  exact Nat.mul_le_mul u (Nat.le_self_pow (by decide : 19 ≠ 0) _)

end QIso.Supplement
