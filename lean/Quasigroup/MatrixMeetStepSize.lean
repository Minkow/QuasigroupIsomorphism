import Quasigroup.MatrixMeetStep

/-! Record the size of the lists before and after compression at every coordinate. Tensor calls are charged separately. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.MatrixMeet
open Carry BlockTest Tensor Gluing Short Schreier Glue
universe u v w z
open Wiring
variable {I : Type v} (A : I → Axis.{u})
attribute [local instance] double
variable {d : ℕ}
variable [Fintype I] (T : ∀ i, Solver (A i))

variable (v : Nat.card (Tuple A) ≤ 2^d)
include v

theorem full_length {i : I} {r g : Both A} {S L : List (Both A)}
    (e : full A T i r S = some (g,L)) :
    L.length ≤ 4*d*(2*2^(2*d)) + 2*d^2 := by
  generalize h : (lifts A i S).pull (compare A T i r S) = q at *
  unfold full at e
  rw [h] at e
  match q with
  | none => contradiction
  | some (a,R) =>
    obtain ⟨c,U,k,len⟩ := (lifts A i S).size h
    have z := projected_short _ _ _ _ k
    have b := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (z.trans (projected_size A i v))
    have eq : R = L := (Prod.mk.inj (Option.some.inj e)).2
    rw [← eq,len]
    exact Nat.add_le_add (kernel_bound A i S v) b

theorem step_length {i : I} {s : State (Both A)} {g : Both A} {L : List (Both A)}
    (e : step A T i s = some (g,L)) : L.length ≤ 2*d^2 := by
  letI := Wiring.finite A
  match s with
  | none => contradiction
  | some (r,S) =>
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Soluble.short_reply (check_ok A) (full A T i r S) e).trans (pair_size A v))

end QIso.MatrixMeet

