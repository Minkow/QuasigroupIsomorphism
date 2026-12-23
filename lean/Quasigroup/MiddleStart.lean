import Quasigroup.MiddleLoop

/-! Collapse duplicate target sets before entering the loop. All original transporters are retained. The estimates are uniform in the parameters of every current call. -/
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
open scoped Classical
open Filter
variable (log : d+2 ≤ 2^W) (inv : 1 ≤ η*W)

include h ex ey z full old room pos in
theorem start (budget : d ≤ g*m) (q : Thinning.Middle η d A) :
    Exit p d η ζ (Thinning.Related H A U) := by
  have y : A.card ≤ (2^g)^m := by
    rw [← pow_mul]
    exact (card_le_univ A).trans (ex.order.trans (Nat.pow_le_pow_right (by decide) budget))
  have c : 2^g ≤ A.card := by
    have t := (size h.room (h.up 15)).trans q.1
    unfold num at t
    exact_mod_cast t
  have t : (H.image U).card ≤ 2^(d*l) := card_image_le.trans old
  apply (loop h ex ey z xs full m l (Finset Y) (H.image U) id A room pos t y c
    (band A h q).2).restrict
  rintro e ⟨j,v,u⟩
  exact ⟨U j,mem_image_of_mem U v,u⟩

def Window (d : ℕ) :=
  ∀ W : ℕ, d+2 ≤ 2^W → W ≤ allowance d →
    ∀ l : ℕ, l ≤ Thinning.priceCap d →
      Width W (scale W d) ∧ Reserve W (scale W d) l (restarts W)

theorem scale_min (b : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ W : ℕ, d+2 ≤ 2^W → b ≤ W := by
  filter_upwards [eventually_ge_atTop (2^b)] with d q
  intro W y
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (q.trans ((Nat.le_add_right _ _).trans y))

theorem window : ∀ᶠ d : ℕ in atTop, Window d := by
  filter_upwards [scale_min 1048576,uniform] with d x y
  exact fun W m => y W (x W m)

include ex ey z old full pos inv in
theorem eliminate (u : Window d) (a : W ≤ allowance d) (cap : l ≤ Thinning.priceCap d)
    (q : Thinning.Middle η d A) :
    Exit p d η ζ (Thinning.Related H A U) := by
  obtain ⟨b,t⟩ := u W ex.log a l cap
  exact start A (establish b inv) ex ey z H U old xs full t pos (all_cost b) q

end QIso.Middle

