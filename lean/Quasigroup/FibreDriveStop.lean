import Quasigroup.FibreDriveTrace

/-! The empty projected image rejects precisely at that restriction. If the active product is trivial, return the current input generators, without enumerating the ambient group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreDrive
open Glue Glue.Active Glue.Family Finset
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 17500
open FibrePass Short Schreier Gluing.Patch
variable {X : Type u}
variable (t : Input C X n k)

variable {i : Mode} (u : Result C i) {p : Bool}

theorem denied (e : restore t u = none) : ¬ (target C i).Nonempty := by
  have h := valid t u
  rw [e] at h
  exact Reply.rejected.mp h

theorem coset_eq (r : C.H) (L : List C.H) (e : restore t u = some (r,L)) :
    target C i = coset r (groupOf L) := by
  have h := valid t u
  rw [e] at h
  exact Set.ext h

def stop (e : C.Run p 1 .no) : Log C p where
  nodes := 1
  state := none
  run := e
  calls := [fee u]
  count := le_rfl
  paid N h _ := by simpa using fee_le u N h

def unit (m : C.Ready) (done : C.activeSize = 1) : Log C true where
  nodes := 1
  state := some (1,t.keys)
  run := .unit m done _ t.generate
  calls := []
  count := Nat.zero_le _
  paid _ _ _ := by simp

def leaf (m : C.Ready) (pos : 1 < C.activeSize) (full : C.A.Full) (last : entire C.K)
    (out : State C.H) (h : (C.terminal m full last).Return (reply out)) : Log C true where
  nodes := 1
  state := out
  run := .leaf m pos full last h
  calls := []
  count := Nat.zero_le _
  paid _ _ _ := by simp

end QIso.FibreDrive

