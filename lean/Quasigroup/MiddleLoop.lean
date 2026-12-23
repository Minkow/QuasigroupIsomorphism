import Quasigroup.MiddleConclude

/-! A unary restart buys its new point name by losing a factor 2^g in the size of the source set. The proof follows one source path and covers all of its target prefixes simultaneously. -/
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
  {J : Type v} (H : Finset J) (U : J → Finset Y) (old : H.card ≤ 2^(d*l))
  (xs : List X) (full : ∀ x, x ∈ xs)
variable (room : Reserve W g l m) (pos : 1 ≤ l)

include h ex ey z full in
theorem loop (m : ℕ) :
    ∀ (l : ℕ) (J : Type v) (H : Finset J) (U : J → Finset Y) (A : Finset X),
      Reserve W g l m → 1 ≤ l → H.card ≤ 2^(d*l) →
      A.card ≤ (2^g)^m → 2^g ≤ A.card → 2^level W g 13*A.card < Fintype.card X →
      Exit p d η ζ (Thinning.Related H A U) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro l J H U A space v names cap big gap
    rcases le_total (num A) ((2:ℝ)^(η*d)) with small|large
    · exact short_exit A h ex H U names space v small big
    have start : Band A W g d η := ⟨large,gap⟩
    have length := stops A h start ex.order
    cases test : restart A g (stop A W g) xs with
    | none => exact halt A h start length ex ey z H U names xs full space test
    | some j =>
      obtain ⟨sub,card,reduced⟩ := smaller A test
      obtain ⟨i,e,limit⟩ := less_fuel reduced cap card
      have fit : Reserve W g (l+1) i := by
        unfold Reserve at *
        rwa [show l+1+i+2 = l+m+2 by omega]
      have n := cost_name ey.order H names
      have c := (Nat.mul_le_mul_left _ (card_le_card sub)).trans_lt gap
      exact (ih i (by omega) (l+1) _ _ (targets U g j.1 j.2.1) _ fit (by omega)
        n limit card c).restrict (fun _ t => fresh A H U t j)

end QIso.Middle

