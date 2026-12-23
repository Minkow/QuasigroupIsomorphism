import Quasigroup.GraphCoverDetect
import Quasigroup.GraphCoverStep

/-! The absence of a slot exit passes to the projected action. Carry the prime fields of the remaining positions without choosing new identifications. -/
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
variable (D : J → Move (B::s) (C::t) → Prop)
    (b₀ : B.V ≃+ C.V) (e₀ : Move s t)
    (p : Focus (B::s) → ℕ)
    [∀ i, Fact (Nat.Prime (p i))]
    [∀ i, Module (ZMod (p i)) i.axis.V]
    [∀ i, Module (ZMod (p i)) (i.send (.cons b₀ e₀)).axis.V]
    (z : close H D (.cons b₀ e₀) p d η ζ)

def tail (p : Focus (B::s) → ℕ) (i : Focus s) := p (.next i)

instance tail_prime (i : Focus s) : Fact (Nat.Prime (tail p i)) :=
  inferInstanceAs (Fact (Nat.Prime (p (.next i))))

scoped instance tail_src (i : Focus s) :
    Module (ZMod (tail p i)) i.axis.V :=
  inferInstanceAs (Module (ZMod (p (.next i))) (Focus.next (B := B) i).axis.V)

def tail_dst (i : Focus s) :
    Module (ZMod (tail p i)) (i.send e₀).axis.V :=
  inferInstanceAs (Module (ZMod (p (.next i)))
    ((Focus.next (B := B) i).send (.cons b₀ e₀)).axis.V)

scoped instance first_src : Module (ZMod (p .here)) B.V :=
  inferInstanceAs (Module (ZMod (p .here)) (Focus.here (B := B) (s := s)).axis.V)

def first_dst : Module (ZMod (p .here)) C.V :=
  inferInstanceAs (Module (ZMod (p .here))
    ((Focus.here (B := B) (s := s)).send (.cons b₀ e₀)).axis.V)

include z in
theorem tail_close :
    letI := tail_dst b₀ e₀ p
    close H (rest D) e₀ (tail p) d η ζ := by
  letI := tail_dst b₀ e₀ p
  exact fun i h => z (.next i) (h.restrict (away H D b₀ e₀ i))

include z in
theorem last_close :
    letI := first_dst b₀ e₀ p
    ¬ Exit (p .here) d η ζ (last H D) := by
  letI := first_dst b₀ e₀ p
  exact fun h => z .here (h.restrict (here H D b₀ e₀))

end QIso.GraphCover

