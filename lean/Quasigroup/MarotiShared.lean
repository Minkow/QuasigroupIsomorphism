import Quasigroup.MarotiConclusion
import Quasigroup.PrimeBridgeLaw
import Quasigroup.FollowUniform
import Quasigroup.BlockExponent

/-! Reuse the two primitive hypotheses from the matrix restriction and the simple-factor estimate. Schreier is needed for table groups only. The soluble block exponent is explicit. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Equiv Diagonal Subgroup
universe u v

namespace Common
variable {c : ℕ} (size : PrimitiveSize.{u}) (law : PrimeCuts.PrimitiveInput.{u} c)

def exponent (c : ℕ) : ℕ := max c 6 + 5

theorem exponent_room : linearConstant (c:ℝ) + 1 ≤ exponent c := by
  unfold linearConstant exponent
  push_cast
  linarith

include size law
theorem positions {G : Type v} [Group G] {Y : Type u} [MulAction G Y] [DecidableEq Y]
    {S : List G} (sol : Soluble.SolubleOn S Y) (n : ℕ) :
    Soluble.Bound S Y (exponent c) n :=
  Soluble.polynomial size.price (PrimeBridge.linear law) exponent_room sol n

variable (outer : Schreier.{u}) {α : Type u} [Fintype α]

include outer
theorem action {G : Type u} [Group G] [Finite G] [Nonempty α]
    (P : Table α) (ρ : G →* Perm α) (faithful : Function.Injective ρ)
    (acts : ∀ g, P.Iso P (ρ g)) :
    omegaSum G ≤ tableConstant c * Real.logb 2 (Fintype.card α) :=
  table_mass size.price (PrimeBridge.linear law) outer P ρ faithful acts

open Follow Follow.Node Geometry Agenda Carry Stack
theorem kernel {P Q : Table α} {C : Config P} {s : Stack.Scale}
    {V : View C Q} {n z : ℕ} (b : Setup α n z s) {a : Hit V.sheet}
    (pack : Uniform a s n z) :
    xi pack.D.matrices.ker ≤ 5*tableConstant c*Real.sqrt ((z^6:ℕ):ℝ)*(s.d*Real.sqrt s.d) :=
  pack.xi_bound b size.price (PrimeBridge.linear law) outer size

end Common

end QIso.Factors

