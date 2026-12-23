import Quasigroup.GraphCoverPeel
import Quasigroup.GraphCoverGuard

/-! A small functional on the prefix gives an exit on one of the actual retained slots. Applying the dual reading after an independent change of coordinates preserves the prime. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.GraphCover
open Finset Filter Fourier Energy Forecast
open Cluster.Paper Numbering.Paper
universe u v w i j t
variable {T W d n k a b l r : ℕ} {η ζ : ℝ}
open Plot Palette Concentration
variable {s t : Shape.{u}} {B C : Block.{u}} {J : Type w}
    (H : Finset J)
variable (D : J → Move s t → Prop) (e₀ : Move s t) (p : Focus s → ℕ)
    [∀ i, Fact (Nat.Prime (p i))]
    [∀ i, Module (ZMod (p i)) i.axis.V]
    [∀ i, Module (ZMod (p i)) (i.send e₀).axis.V]
    (h : Costs T d η) (bound : H.card ≤ 2^prefixBits T) (z : close H D e₀ p d η ζ)

open scoped Panel
include h bound z in
theorem detect (S : Finset (Cell s →+ ZMod (Fintype.card (Cell s))))
    (N : J → Finset (Cell t →+ ZMod (Fintype.card (Cell t))))
    (pair : ∀ j ∈ H, ∀ e, D j e →
      Cluster.Paired e.act (ZMod.ringEquivCongr (Fintype.card_congr e.act.toEquiv)).toAddEquiv
        S (N j)) :
    ¬Tiny S d η := by
  intro b
  obtain ⟨i,y⟩ := Forecast.detect (Panel.product s) p S b
  let M := fun j => readings (Panel.target e₀) p (N j) i
  apply z i
  refine Or.inl (Or.inr (Thinning.restrict
    (point H (readings (Panel.product s) p S i) M h bound y) ?_))
  rintro _ ⟨_,⟨j,v,e,m,rfl⟩,rfl⟩
  exact ⟨j,v,readings_move (Panel.product s) p S (Panel.target e₀) e.act
    (Panel.components e₀ e) (Fintype.card_congr e.act.toEquiv) (Panel.aligns e₀ e)
    (pair j v e m) i⟩

include h bound z in
theorem no_forms (A : Cell s → Finset B.V) (G : J → Cell t → Finset C.V)
    (couple : ∀ j ∈ H, ∀ e, D j e →
      ∃ b : B.V ≃+ C.V, ∀ x y, y ∈ A x ↔ b y ∈ G j (e.act x)) :
    NoForms H A G d η := by
  intro S N move
  apply detect H D e₀ p h bound z S N
  intro j v e m
  obtain ⟨b,w⟩ := couple j v e m
  exact move j v e.act b w

end QIso.GraphCover

