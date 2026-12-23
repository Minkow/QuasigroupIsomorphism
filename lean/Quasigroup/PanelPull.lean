import Quasigroup.PanelSpread

/-! A failed test descends to an original position. No arbitrary bijection between repeated copies is allowed, even for equal alphabets. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.Panel
open Finset Forecast Plot Palette Concentration
universe u v w
variable {s t : Shape.{u}} {Z : Type v} {J : Type w} {T W d p a b : ℕ} {η ζ : ℝ}
  (H : Finset J) (f : Cell s → Z) (g : J → Cell t → Z) (e₀ : Move s t)
  (z : Failure W 1 (panel f (sideLen d)))
  (h : Config T d η) (r : Thinning.Room d) (cap : H.card ≤ 2^Numbering.Paper.prefixBits T)
  (len : s.length ≤ T) (small : Small t d)
  (k : W ≤ T) (w : 0 < W) (inv : 1 ≤ η*W) (price : 1 ≤ ζ*W)
  (q : Thinning.Ratio η d a b) (up : η ≤ 1)
  (lg : d+2 ≤ 2^W) (ok : Middle.Window d)

def allowed (e : Move s t) := ∃ j ∈ H, ∀ x, g j (e.act x) = f x

def action (i : Focus s) :=
  fun u : i.axis.V ≃+ (i.send e₀).axis.V =>
    ∃ e : Move s t, allowed H f g e ∧ u = i.rebase e (i.send e₀) (i.unique _ _)

def Tested (W d : ℕ) (η ζ : ℝ) (M : Slot (Move s t)) :=
  ∀ (p : ℕ) [Fact p.Prime] [Module (ZMod p) M.src.V] [Module (ZMod p) M.dst.V],
    p ≤ 2^W → (2:ℝ)^(20*η*d) ≤ Fintype.card M.src.V →
    Exit p d η ζ (fun u => ∃ e : Move s t, allowed H f g e ∧ u = M.action e)

include h r cap len small k w inv price q up lg ok in
theorem pullback (bad : Unresolved W d f) :
    ∃ i : Focus s, Tested H f g W d η ζ (slot e₀ id i) := by
  obtain ⟨z⟩ := bad
  obtain ⟨i,e⟩ := old e₀ z.pos
  refine ⟨i,?_⟩
  rw [← e]
  intro p hp src dst prime size
  letI : Module (ZMod p) z.pos.axis.V := src
  letI : Module (ZMod p) (Thinning.place f e₀ z).axis.V := dst
  apply (Middle.failed_panel H f g e₀ z h r cap len small k w inv price q up lg ok
    prime size).restrict
  rintro u ⟨m,⟨j,y,a⟩,v⟩
  exact ⟨j,y,m,a,v⟩

end QIso.Panel

