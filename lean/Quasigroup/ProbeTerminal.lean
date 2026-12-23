import Quasigroup.ProbeReduction
import Quasigroup.LargeImage

/-! The large-image leaf no longer asks for tests, potentials or a bound
on their number. The size estimate follows from the two input ranks. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Module Short Congruence
attribute [local instance] diagonal
universe u v w α β γ κ μ ν
variable {p : ℕ} [Fact p.Prime] {h L m k : ℕ} {Q : Problem.{u,v,w} p} {s : Q.Input}

structure Layout (Q : Problem.{u,v,w} p) (s : Q.Input) (h L : ℕ) where
  cut : Q.Cut s L
  V : Type v
  [add : AddCommGroup V]
  [vec : Module (ZMod p) V]
  [dim : FiniteDimensional (ZMod p) V]
  pins : ℕ
  fixed : ℕ
  width : finrank (ZMod p) V ≤ h
  limits : pins ≤ h ∧ fixed ≤ h^2
  description : letI := Q.projected.coefficients
    letI : DistribMulAction Q.Joint Q.projected.M := Q.projected.onM
    Presentation.{v,0,0,α,β,γ,κ,μ,ν,v,w} cut.C Q.projected.M p V
      (Fin pins) (Fin fixed) (Q.a*Q.b) L L L

namespace Layout
attribute [instance] add vec dim
variable (D : Q.Layout s h L)

def prepare (fit : Q.Fits h) : Q.Prepared s h L := by
  letI := Q.projected.coefficients
  letI : DistribMulAction Q.Joint Q.projected.M := Q.projected.onM
  letI : FiniteDimensional (ZMod p) Q.projected.M := Module.Finite.of_finite
  have low : finrank (ZMod p) Q.projected.M ≤ h^2 :=
    Q.projected.dimension.trans (by rw [pow_two]; exact Nat.mul_le_mul fit.1 fit.2)
  exact {
    cut := D.cut
    V := D.V
    tests := Congruence.count p Q.projected.M D.V
    pins := D.pins
    fixed := D.fixed
    width := D.width
    size := ⟨Congruence.count_le low D.width,D.limits⟩
    data := D.description.prepare D.cut.restrict.generators D.cut.restrict.generates D.cut.branch }

theorem correct (fit : Q.Fits h) (v : Q.M) :
    (∀ g, Q.P.error g = v ↔ ((D.prepare fit).solve v).val.denotes g) ∧
    ((D.prepare fit).solve v).val.number ≤ Nat.log2 (Nat.card Q.G) + 2*(L-1) ∧
    D.cut.restrict.reps.length ≤ L ∧ D.cut.restrict.generators.length ≤ 2*s.val.length*L :=
  (D.prepare fit).correct v
end Layout

end QIso.Tensor.Problem
