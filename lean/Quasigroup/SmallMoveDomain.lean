import Quasigroup.SmallMoveMachine

/-! Correctness of the computed list in the original group. After passing to a faithful completely reducible quotient, its preimage agrees with the characteristic domain. -/
set_option autoImplicit false
namespace QIso.SmallMove
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
  Short Cut
universe u v w t
variable {W : Type v} [Group W] {I : Type t} {p d l c : ℕ} [Fact p.Prime]
    (F : Family.{u,v,t} W I p)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

variable {G : Type v} [Group G] {X : Type w} {Y : Type*}
    [MulAction W X] [MulAction G Y]
    [DecidableEq X] [DecidableEq Y] [DecidableEq I]
    [DecidableEq (Equiv.Perm I)] [∀ i, DecidableEq (F.Q i).X]
    [∀ i, DecidableEq (F.Q i).Marginal]
    (U : List X) (V : List Y) (m : ℕ) (S : List G) (π : G →* W)
    (h : ∀ i w, F.act w i = i ↔ w ∈ F.stab i) (order : List I)

variable [Finite G] [Finite W] [Finite Y] [Finite X] [Fintype I] {q : ℕ}
    (e : ∀ i, Module.Basis (Fin (F.Q i).a) (ZMod p) (F.Q i).X)
    (gen : groupOf S = ⊤) (onto : Function.Surjective π)
    (bg : Sims.Base (⊤ : Subgroup G) V) (bw : Sims.Base (⊤ : Subgroup W) U)
    (deg : Nat.card X + Nat.card Y ≤ m)
    (vol : ∑ i, (F.Q i).a ≤ d) (all : ∀ i, i ∈ order)
    (law : PrimitiveLaw.{u,v,v} p c)
    (cheap : needed c d ≤ l^2/2) (large : 8*d ≤ l^2/2)
    (ord : Nat.card G ≤ 2^q)
include gen onto bg bw deg vol all law cheap large ord

theorem computed_large :
    let T := machine F U V m S π h order (fun i => (F.Q i).a) (fun i j => e i j) d l q
    groupOf T = (Family.large W p l).comap π ∧ 2^T.length ≤ Nat.card G := by
  have room : needed c d ≤ l^2 := by omega
  have eq := bridge_derived F vol room law
  haveI n : ⁅bridge F l,bridge F l⁆.Normal := by rw [eq]; infer_instance
  have ok := machine_gate F U V m S π h order e gen onto bg bw deg vol all law cheap large
  have out := pull_exact V m S π U bg bw deg gen onto ord ok (bridge_price F vol room law)
  rw [←eq]
  exact ⟨out.1,out.2.1⟩

theorem computed_domain (ker : π.ker = Finest.core p G) :
    let T := machine F U V m S π h order (fun i => (F.Q i).a) (fun i j => e i j) d l q
    groupOf T = Finest.domain p l G ∧ 2^T.length ≤ Nat.card G := by
  rw [←Finest.preimage l onto ker]
  exact computed_large F U V m S π h order e gen onto bg bw deg vol all law cheap large ord

end QIso.SmallMove

