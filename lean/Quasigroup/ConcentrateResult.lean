import Quasigroup.ConcentratePinned
import Quasigroup.ConcentrateSplit
import Quasigroup.ConcentrateCharge
import Quasigroup.MiddleBoard

/-! Close the high-energy case uniformly. Each true map is covered by naming the image of the single accepted source point. The total trial charge also counts false target names. -/
noncomputable section
set_option autoImplicit false
open scoped Pointwise
namespace QIso.Concentration
open Finset Entropy
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {S : Finset X} {T : Finset Y} {e : X ≃+ Y}
  (c : Energy.carries e.toEquiv S T) (U : AddSubgroup X)
variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {p W g d k a : ℕ} {η ζ : ℝ}
open Forecast
variable (A : Finset X)
variable {x : X}
open Middle
variable (u : accept A k x = true)
variable [Fact p.Prime] [Module (ZMod p) X] (h : Extent X p W d)
variable {l m : ℕ} (cond : Conditions W g d η)
  (r : Reserve W g l m) (b : Large A W g k d η)
variable [Module (ZMod p) Y] (hy : Extent Y p W d)
  (z : 1 ≤ ζ*W) {J : Type w} (H : Finset J) (D : J → Finset Y)
  (old : H.card ≤ 2^(d*l)) (xs : List X) (full : ∀ x, x ∈ xs)

def result (k : ℕ) (j : J × Y) := pointed (D j.1) k j.2

include u in
omit [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y] in
theorem named (e : X ≃+ Y) (t : Thinning.Related H A D e) :
    pinned (H ×ˢ univ) (pointed A k x) (result D k) e := by
  obtain ⟨j,v,y⟩ := t
  exact ⟨(j,e x),mem_product.mpr ⟨v,mem_univ _⟩,relabel A u y⟩

include h hy cond r b z old full in
theorem high_energy : Exit p d η ζ (Thinning.Related H A D) := by
  obtain ⟨x,_,_,v⟩ := first_ok A b xs full
  obtain ⟨s,t⟩ := margins A v h cond b
  exact (pinned_exit cond r z (H ×ˢ univ) _ (result D k) h.prime b.small
    (cost_name hy.order H old) s t).restrict (named A v H D)

include hy cond r b z old in
omit [Module (ZMod p) X] [DecidableEq X] in
theorem target_work :
    (↑(∑ j ∈ H ×ˢ (univ : Finset Y), charge (D j.1) W d k j.2):ℝ) ≤ 2^(ζ*d^2/16) := by
  have y := (price cond r).1
  exact combined hy cond (H ×ˢ univ) (fun j => D j.1) Prod.snd (l := l)
    (by omega) (cost_name hy.order H old) b.positive b.small z

end QIso.Concentration

