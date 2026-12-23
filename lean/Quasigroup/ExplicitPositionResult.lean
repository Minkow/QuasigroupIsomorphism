import Quasigroup.ExplicitPositionBound

/-! The two counts belong to one computation. Only the restricted answer, after intersection, decides the input. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ExplicitPosition
open Carry Wiring Wiring.Copies Short Schreier Glue
universe u v w z t r l
variable {I : Type v} {A : I → Axis.{u}} {C : Type w} [Group C]
    {X : Type z} [MulAction C X] {Z : Type t} {d a : ℕ}
attribute [local instance] DiagonalAction.onPoints DiagonalAction.enumeration
open FlagRun
variable [Fintype I]
namespace Model
variable (M : Model C X A a) (r : C) (S : List C) (c e : X → Z)
    (T : ∀ i, MatrixMeet.Solver (A i)) (P : M.Search r S c e d) (D : P.Data)

structure Result (r : C) (S : List C) (c e : X → Z) (d flags tensors : ℕ)
    (s : State C) : Prop where
  cost : ((flags+tensors:ℕ):ℝ) ≤ 2^(24*(d:ℝ)^((2:ℝ)-σ))
  exact : (reply s).Correct (residual r S c e)
  reject : s = none ↔ ¬∃ g, residual r S c e g
  hit : ∀ u L, s = some (u,L) → residual r S c e u ∧ L.length ≤ d^2 ∧
    ∀ g, g ∈ groupOf L ↔ g ∈ groupOf S ∧ ScalarOrbit.Matches c c g

theorem complete (b : Budget A a d) :
    Result r S c e d (M.nodes r S c e P D) (M.calls r S c e T P D) (M.out r S c e T P D) := by
  have h := M.output r S c e T P D b
  refine ⟨M.combined r S c e T P D b,h,MatrixMeet.no_iff h,?_⟩
  intro u L g
  rw [g] at h
  exact ⟨Reply.contains h,M.short T r S b.total g,(stabilizer r S c e h).2.2⟩

def reference (b : Budget A a d) :=
  let R := M.build r S c e b
  M.out r S c e (fun i => MatrixMeet.elementary (A i)) R R.fallback

theorem reference_correct (b : Budget A a d) :
    (reply (M.reference r S c e b)).Correct (residual r S c e) :=
  M.output r S c e _ _ _ b

end Model

open Filter

theorem positions :
    ∀ᶠ d : ℕ in atTop, ∀ {I : Type v} [Fintype I] (A : I → Axis.{u}),
      Nat.card (Tuple A) ≤ 2^d → (Fintype.card I:ℝ) ≤ (d:ℝ)^σ →
      Real.logb 2 (modulus A) ≤ (d:ℝ)^σ →
      ∀ {a : ℕ}, a+1 ≤ size d → ∀ (M : Model C X A a)
      (r : C) (S : List C) (c e : X → Z), ∃ P : M.Search r S c e d,
      ∀ T D, Model.Result r S c e d (M.nodes r S c e P D) (M.calls r S c e T P D)
        (M.out r S c e T P D) := by
  filter_upwards [room] with d h
  intro I _ A v m n a k M r S c e
  have b : Budget A a d := ⟨h,v,m,n,k⟩
  exact ⟨M.build r S c e b,fun T D => M.complete r S c e T _ D b⟩

end QIso.ExplicitPosition

