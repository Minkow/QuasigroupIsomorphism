import Quasigroup.ShearBillTrace

/-! Replay the actual quotient solver in Action.recover. A correction can fail after a successful quotient search, but success cannot bypass the quotient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ShearBill
open DigitTrace LiftMeter Shifts Short Glue Schreier
universe u v w z
variable {G : Type u} [Group G] {n m : ℕ} {l : Prices}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 14500
variable [Finite G] {I D : Type u} [AddCommGroup D] {R : Type} [AddCommGroup R]
    {Z : Type} {K : Type} {B : K → Type} [∀ k, AddCommGroup (B k)]
    {P : Action G I D R} {φ : ∀ k, R →+ B k} {f h : Pattern I R Z}

variable {N : Subgroup G} [N.Normal] (d : P.Layer N) [DecidableEq R] [Finite R] [Fintype K]
    {L : List f.Open} {cap : ℕ} {T : List N} {member : G → List G → Bool}
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (split : Split φ) (gen : groupOf T = ⊤) (all : ∀ i, i ∈ L) (bound : Nat.card R ≤ cap)
    (M : Meter P φ f h n) (read : MeterLog M l)
    (s : State G) (valid : (reply s).Correct (P.Coarse φ f h))

def recover : Trace s
    (Action.recover member ok d L cap T split gen all bound M.erase s valid).val n l := by
  match s with
  | none => exact ⟨0,Log.empty _,Nat.zero_le _,fun _ => ⟨rfl,rfl⟩,fun nz => (nz rfl).elim⟩
  | some (g,U) =>
    let q : P.CoarseAnswer φ f h g U := ⟨valid⟩
    let z := M.solve q
    refine ⟨z.calls,read q,z.upper,by simp,?_⟩
    intro nz
    exact z.full (fun e => nz (by
      change q.back d L cap T member z.state = none
      rw [e]
      rfl))

end QIso.ShearBill

