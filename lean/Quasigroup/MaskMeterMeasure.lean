import Quasigroup.CoupledDirect

/-! A priced call returns the actual coset and one nonnegative integer. Unit cost counts every call, including those that find no transporter. -/
set_option autoImplicit false
namespace QIso.MaskMeter
open Short Schreier Glue Soluble
universe u v w z r
variable {G : Type u} {X : Type v} {k : ℕ}
set_option maxHeartbeats 480000

open Coupled
variable {F : Type w} {C : Type z} {Y : Type v} {A : Type r}
    [Group G] [Group F] [Group C]
    [MulAction G Y] [MulAction F Y] [MulAction C Y]
    [Fintype Y] [DecidableEq Y]
    (d : Data G F C Y) (m : Methods G C Y A)

structure Measure (m : Methods G C Y A) (k : ℕ) where
  apply : List C → (Y → Option A) → (Y → Option A) → State C × ℕ
  eq : ∀ S c e, (apply S c e).1 = m.colors S c e
  price : ∀ S c e, (apply S c e).2 ≤ k

def unit : Measure m 1 := ⟨fun S c e => (m.colors S c e,1),fun _ _ _ => rfl,fun _ _ _ => le_rfl⟩

omit [MulAction G Y] [MulAction C Y] [MulAction F Y] [Fintype Y] [DecidableEq Y] in
theorem fuel (test : G → Bool) (S T : List G) (n : ℕ) :
    (grow test S n T).length ≤ T.length+n := by
  induction n generalizing T with
  | zero => rw [grow,Nat.add_zero]
  | succ n ih =>
    rw [grow]
    cases next test S T with
    | none => exact Nat.le_add_right _ _
    | some x =>
      have a := ih (x::T)
      rw [List.length_cons] at a
      exact a.trans (by omega)

theorem fuel_cap (S : List G) (x : d.Label) :
    (d.reps x S).length ≤ Fintype.card Y+1 :=
  (fuel (d.test x) S [1] (Fintype.card Y)).trans_eq (Nat.add_comm _ _)

end QIso.MaskMeter

