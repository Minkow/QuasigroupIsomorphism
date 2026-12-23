import Quasigroup.ExplicitPositionUniform
import Quasigroup.CoupledDirect

/-! For an orbit mask each restriction receives one complete transporter, on the exact subgroup passed by the coupled search. No orbit-specific supports are assumed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ExplicitPosition
open Carry Wiring Wiring.Copies Short Schreier Glue
universe u v w z t r l
variable {I : Type v} {A : I → Axis.{u}} {C : Type w} [Group C]
    {X : Type z} [MulAction C X] {Z : Type t} {d a : ℕ}
attribute [local instance] DiagonalAction.onPoints DiagonalAction.enumeration
namespace Model
variable [Fintype I] (M : Model C X A a) (b : Budget A a d)

structure Supply (M : Model C X A a) [Fintype I] (b : Budget A a d) (Z : Type t) where
  solve : ∀ i, MatrixMeet.Solver (A i)
  data : ∀ (S : List C) (c e : X → Option Z), (M.build 1 S c e b).Data

def baseline (Z : Type t) : Supply M b Z :=
  ⟨fun i => MatrixMeet.elementary (A i),fun S c e => (M.build 1 S c e b).fallback⟩

variable {M b} (D : Supply M b Z)

def Supply.colors (S : List C) (c e : X → Option Z) :=
  M.out 1 S c e D.solve (M.build 1 S c e b) (D.data S c e)

theorem Supply.ok (S : List C) (c e : X → Option Z) :
    (reply (D.colors S c e)).Correct (fun g => g ∈ groupOf S ∧ ∀ x, c x = e (g • x)) := by
  intro g
  rw [colors,←M.output 1 S c e _ _ _ b]
  change _ ↔ (1:C)⁻¹*g ∈ groupOf S ∧ ScalarOrbit.Matches c e g
  rw [inv_one,one_mul]
  rfl

variable {G : Type r} [Group G] {Y : Type l} [MulAction G Y] [DecidableEq Y]
    (π : G →* C) (V : List Y) (n : ℕ)

def Supply.methods : Coupled.Methods G C X Z :=
  letI := MulAction.compHom (Tuple A) M.rep
  Coupled.withBases π (MatrixMeet.first A) V (Nat.card (Tuple A)) n D.colors

theorem Supply.valid [Finite Y] (v : Nat.card Y ≤ n) (h : Sims.Base (⊤ : Subgroup G) V) :
    Coupled.Valid (D.methods π V n) π := by
  letI := MulAction.compHom (Tuple A) M.rep
  exact Coupled.based π (MatrixMeet.first A) V _ _ le_rfl v
    (Sims.base_over _ _ M.inj (MatrixMeet.first_ok A)) h D.colors D.ok

end Model

end QIso.ExplicitPosition

