import Quasigroup.MiddleClear

/-! Every failed panel supplies a genuine exit on its failed slot. No condition is imposed on the sets produced on spurious target prefixes. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.Middle
open Finset Forecast Plot Palette Concentration
universe u v w
variable {s t : Shape.{u}} {Z : Type v} {J : Type w} {T W d p a b : ℕ} {η ζ : ℝ}
  (H : Finset J) (f : Cell s → Z) (g : J → Cell t → Z) (e₀ : Move s t)
  (z : Failure W 1 (panel f (sideLen d)))
  (h : Config T d η) (r : Thinning.Room d) (cap : H.card ≤ 2^Numbering.Paper.prefixBits T)
  (len : s.length ≤ T) (small : Small t d)
  (k : W ≤ T) (w : 0 < W) (inv : 1 ≤ η*W) (price : 1 ≤ ζ*W)
  (q : Thinning.Ratio η d a b) (up : η ≤ 1)
  (lg : d+2 ≤ 2^W) (ok : Window d)

variable [Fact p.Prime] [Module (ZMod p) z.pos.axis.V]
  [Module (ZMod p) (Thinning.place f e₀ z).axis.V]
  (prime : p ≤ 2^W)
  (ambient : (Fintype.card z.pos.axis.V:ℝ) ≥ 2^(20*η*d))

include h r cap len small k w inv price q up lg ok prime ambient in
theorem failed_panel : Exit p d η ζ (Thinning.acts H f g e₀ z) := by
  have run := Thinning.panel_result H f g e₀ z h r cap len small k w inv prime q up ambient
  have t := axis_size (Thinning.place f e₀ z) (small_layout small)
  have y : Fintype.card z.pos.axis.V ≤ 2^d :=
    (Fintype.card_congr (z.pos.linear (gridMove e₀ (sideLen d))).toEquiv).le.trans t
  have a : Extent z.pos.axis.V p W d := ⟨h.positive,w,prime,lg,y⟩
  have b : Extent (Thinning.place f e₀ z).axis.V p W d := ⟨h.positive,w,prime,lg,t⟩
  exact from_reduction _ a b price _ _ _ (Palette.all _) (by omega)
    inv ok (k.trans h.auxiliary) run

end QIso.Middle

