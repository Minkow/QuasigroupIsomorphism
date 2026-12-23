import Quasigroup.NumberClimb

/-! Every returned low-image combination is nonzero, and the short branch spans the original list with a uniform image lower bound. -/
set_option autoImplicit false
namespace QIso.Numbering
open Finset Cluster
universe u v w i j s t
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {K : Type w} [Field K] [Module K Y] {r n R : ℕ}
  {B : Fin n → X →+ Y} {L : X →+ Y}
attribute [local instance] Interpolate.homEq
variable [Fintype X] [DecidableEq Y] [Fintype K]
  {A : List (X →+ Y)} {ks : List K}

theorem climb_ok (enough : ∀ k, k ∈ ks) (h : Strong K B R) (w : ∀ i, B i ∈ A)
    {fuel : ℕ} (size : n + fuel = r) :
    Correct A r R (climb ks A R fuel n B) := by
  induction fuel generalizing n with
  | zero => exact ⟨size,w,h⟩
  | succ j ih =>
    rw [climb]
    cases e : A.find? (outside K B) with
    | none => exact ⟨by omega,w,h,complete e⟩
    | some L =>
      dsimp only
      have m := step_mem (List.mem_of_find?_eq_some e) w
      have o := free (List.find?_some e)
      cases u : (words ks n).find? (close R B L) with
      | some v =>
        exact ⟨by omega,by omega,m,by rw [step_value]; exact sub_ne_zero.mpr (o v),
          by rw [step_value]; exact (nearby _).mp (List.find?_some u)⟩
      | none => exact ih (extend_tuple enough h u) m (by omega)

theorem scan_ok (enough : ∀ k, k ∈ ks) (A : List (X →+ Y)) (r R : ℕ) :
    Correct A r R (scan ks A r R) :=
  climb_ok enough (first K R) (fun i => Fin.elim0 i) (Nat.zero_add r)

end QIso.Numbering

