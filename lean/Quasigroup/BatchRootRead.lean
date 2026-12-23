import Quasigroup.BatchRootSolve

/-! Recover a point witness at a fixed base parameter. A singleton search can recognize a contributing branch from its nonempty status alone. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchRoot
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
variable [Fintype α] (U : Family.Base V G) (M N : Side α D)
    (i j : V.Names) (a : BatchWalk.Access G n c ε) (m : BatchWalk.Room α n)

variable {U M N i j} {g : G}
abbrev Single (U : Family.Base V G) (M N : Side α D) (i j : V.Names)
    (g : G) (n c : ℕ) (ε : ℝ) :=
  Attempt U M N i j (some (g,[])) n c ε

omit [Fintype α] in
theorem first_ok (t : Single U M N i j g n c ε) :
    t.state.isSome = true ↔ Has t.state g := by
  cases e : t.state with
  | none => exact iff_of_false (fun h => Bool.false_ne_true h) (fun h => h)
  | some z =>
    obtain ⟨h,S⟩ := z
    have k : Has t.state h := by rw [e]; exact Motion.base _ _
    have u : g⁻¹*h ∈ groupOf ([] : List G) := (t.sound h k).1
    rw [show groupOf ([] : List G) = ⊥ from by simp [groupOf],Subgroup.mem_bot,inv_mul_eq_one] at u
    subst h
    exact iff_of_true rfl (Motion.base _ _)

variable (w : Display U) (g : G) (ok : Allows U M N i j g)

def lookup := (tries U M N i j a m w g []).find? fun t => t.state.isSome

theorem lookup_iff : (lookup (M := M) (N := N) (i := i) (j := j) a m w g).isSome = true ↔
    Allows U M N i j g := by
  rw [lookup,List.find?_isSome]
  refine Iff.trans ?_ ((by_tuple U M N i j a m w g [] g).symm.trans
    (and_iff_right (Motion.base g [])))
  exact exists_congr fun t => and_congr Iff.rfl (first_ok t)

def read : {e : Perm α // Good U M N i j g e} := by
  let o := lookup (M := M) (N := N) (i := i) (j := j) a m w g
  have h : o.isSome = true := (lookup_iff a m w g).mpr ok
  let t := o.get h
  have e : (tries U M N i j a m w g []).find? (fun v => v.state.isSome) = some t :=
    (Option.some_get _).symm
  have p := List.find?_some e
  let b := (first_ok t).mp p
  exact ⟨t.supply g b,(t.sound g b).2⟩
end QIso.BatchRoot

