import Quasigroup.MiddleStart
import Quasigroup.ThinningPanel

/-! Eliminate the residual intermediate-size premise of any thinning run. The names inherited from the run count toward the restart reserve. -/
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

include ex ey z pos inv full in
theorem from_reduction (w : Window d) (k : W ≤ allowance d)
    {L : List (X →+ ZMod p)} {R : X ≃+ Y → Prop}
    (run : Thinning.Reduction A H U p W l d a b η L xs R) :
    Exit p d η ζ R := by
  obtain ⟨path,flag,_,_,cap,y|⟨_,u,t,m⟩⟩ := run
  · exact Or.inl y
  exact (eliminate _ ex ey z _ _ t xs full (by omega) inv w k cap u).restrict m

end QIso.Middle

