import Quasigroup.RefuteVerify
import Quasigroup.RefuteSuffix

/-! Even when both streams are supplied by a third party, acceptance of a stream precludes acceptance of any strict extension or truncation. -/
set_option autoImplicit false
namespace QIso.Refute
open Miller Equiv Finset
universe u v
variable {α : Type u} {n k b : ℕ}
variable (P Q : Table (Fin n))

theorem exact_end {u v : List ℕ} (a : verify P Q u = true)
    (b : verify P Q (u++v) = true) : v = [] := by
  rw [verify] at a b
  rw [List.mapM_append] at b
  cases h : u.mapM (parse n) with
  | none => rw [h] at a; contradiction
  | some x =>
    rw [h] at a b
    cases m : v.mapM (parse n) with
    | none => rw [m] at b; contradiction
    | some y =>
      rw [m] at b
      change checked (standard n) P Q n x = true at a
      change checked (standard n) P Q n (x++y) = true at b
      rw [checked_iff] at a b
      have e := suffix (standard n) P Q _ _ _ _ a y
      rw [b,List.nil_append] at e
      obtain rfl := (Option.some.inj e).symm
      cases v with
      | nil => rfl
      | cons i t =>
        rw [List.mapM_cons] at m
        cases s : parse n i <;> cases t' : t.mapM (parse n) <;>
          simp [s,t'] at m

theorem strict {u v : List ℕ} (h : v ≠ []) (a : verify P Q u = true) :
    verify P Q (u++v) = false :=
  Bool.eq_false_iff.mpr fun b => h (exact_end P Q a b)

end QIso.Refute

