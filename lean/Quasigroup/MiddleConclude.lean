import Quasigroup.ConcentrateResult

/-! Two terminal tests in the unary reduction. A successful energy test retains all existing names. A failed one supplies a forced independent grid. -/
set_option autoImplicit false
namespace QIso.Middle
open Finset
universe u v w i t
variable {W g a b j k s d l m p r : ℕ}
open Forecast Energy
variable {η ζ : ℝ} {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A : Finset X) {B : Finset X} (h : Conditions W g d η)
open Returns Concentration
variable (u : Band A W g d η) (v : At A W g s)
variable [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y]
  (ex : Extent X p W d) (ey : Extent Y p W d) (z : 1 ≤ ζ*W)
  {J : Type w} (H : Finset J) (U : J → Finset Y) (old : H.card ≤ 2^(d*l))
  (xs : List X) (full : ∀ x, x ∈ xs)
variable (room : Reserve W g l m) (pos : 1 ≤ l)

include h u v ex ey z old full room in
theorem halt (q : restart A g s xs = none) :
    Exit p d η ζ (Thinning.Related H A U) := by
  cases e : detect A W g s with
  | none =>
    have t := (price h room).1
    exact Or.inl (Or.inl (board A h u v ex.prime ey.order H U old xs full (by omega) q e))
  | some i =>
    have b := detected A h u v e
    exact (high_energy _ ex h room b ey z H (fun j => atLength (U j) g i)
      old xs full).restrict (fun _ c => on_prefix A H U c)

include h ex old room pos in
omit [DecidableEq X] [DecidableEq Y] [Fintype Y] in
theorem short_exit (few : num A ≤ 2^(η*d)) (big : 2^g ≤ A.card) :
    Exit p d η ζ (Thinning.Related H A U) := by
  have r := room_before h room
  exact Or.inl (Or.inl (Thinning.short H U h.inverse h.one pos (r.trans h.bottom) old few
    ((sufficient h ex.prime r).trans big)))

theorem less_fuel (y : a*2^g < b) (t : b ≤ (2^g)^m) (v : 2^g ≤ a) :
    ∃ i, m = i+1 ∧ a ≤ (2^g)^i := by
  cases m with
  | zero =>
    have s : 1 ≤ a*2^g := Nat.mul_pos ((Nat.pow_pos (by decide : 0 < 2)).trans_le v)
      (Nat.pow_pos (by decide))
    rw [pow_zero] at t
    omega
  | succ i =>
    rw [pow_succ] at t
    exact ⟨i,rfl,Nat.le_of_mul_le_mul_right (y.le.trans t) (by positivity)⟩

end QIso.Middle

