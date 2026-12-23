import Quasigroup.ThinningReduce

/-! Only one ordered array is needed. A failed slot inherits the component maps of every true transporter, including every choice of earlier prefix. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.Thinning
open Finset Forecast Plot Palette
universe u v w
variable {s t : Shape.{u}} {Z : Type v} {J : Type w} {T W d p a b : ℕ} {η : ℝ}
  (H : Finset J) (f : Cell s → Z) (g : J → Cell t → Z) (e₀ : Move s t)
  (z : Failure W 1 (panel f (sideLen d)))

abbrev place := z.pos.send (gridMove e₀ (sideLen d))

def acts (u : z.pos.axis.V ≃+ (place f e₀ z).axis.V) :=
  ∃ j ∈ H, ∃ e : Move s t, (∀ x, g j (e.act x) = f x) ∧
    u = z.pos.rebase (gridMove e (sideLen d)) (place f e₀ z) (z.pos.unique _ _)

def data (j : J × (place f e₀ z).Names) :=
  z.destination (gridMove e₀ (sideLen d)) (panel (g j.1) (sideLen d)) j.2

variable (h : Config T d η) (r : Room d) (cap : H.card ≤ 2^Numbering.Paper.prefixBits T)
  (len : s.length ≤ T) (small : Small t d)

include h cap small in
theorem mapped :
    ((place f e₀ z).casesFor H).card ≤ 2^(d*(1+z.pos.depth)) ∧
    ∀ u, acts H f g e₀ z u →
      Related ((place f e₀ z).casesFor H) z.source (data f g e₀ z) u := by
  have v : H.card ≤ 2^(d*1) := by
    rw [mul_one]
    exact cap.trans (Nat.pow_le_pow_right (by decide) (persistent h.window h.positive))
  have t' := z.cover H (fun j => panel (g j) (sideLen d))
    (gridMove e₀ (sideLen d)) (small_layout small) v
  refine ⟨t'.1,?_⟩
  rintro _ ⟨j,m,e,c,rfl⟩
  obtain ⟨x,y,_,u⟩ := t'.2 j m _ (panel_change e _ _ c _)
  exact ⟨x,y,u⟩

variable [Fact p.Prime] [Module (ZMod p) z.pos.axis.V]
  [Module (ZMod p) (place f e₀ z).axis.V]
  (k : W ≤ T) (w : 0 < W) (inv : 1 ≤ η*W) (prime : p ≤ 2^W)
  (q : Ratio η d a b) (up : η ≤ 1)
  (ambient : (Fintype.card z.pos.axis.V:ℝ) ≥ 2^(20*η*d))

include h cap small r len k w inv prime q up ambient in
theorem panel_result :
    Reduction z.source ((place f e₀ z).casesFor H) (data f g e₀ z)
      p W (1+z.pos.depth) d a b η (enumeration _) (enumeration _) (acts H f g e₀ z) := by
  obtain ⟨x,y⟩ := mapped H f g e₀ z h cap small
  have c := reduce z.source _ (data f g e₀ z) (enumeration _) (enumeration _)
    (Palette.all _) (Palette.all _) inv w (by omega) x
    (axis_size _ (small_layout small)) (enumeration _) (Palette.all _)
    (first_price h.window len f z) r (k.trans h.auxiliary) prime q up ambient z.violation
  exact c.restrict _ _ _ _ _ y

end QIso.Thinning

