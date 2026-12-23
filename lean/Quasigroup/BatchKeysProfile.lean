import Quasigroup.BatchKeysSlice

/-! A restriction agrees with a given element of the kernel on its own coordinate. Its extension contributes the trivial element to all the other coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchKeys
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
open BatchRoot BatchAll
open BatchMove
variable [Fintype α] (U : Family.Base V G) (f : α → D) (i j : V.Names)

abbrev K := (U.base (paint P f)).ker
variable (z : K U f) (x : Row U f i)

omit [Fintype α] in
theorem match_row : Good U (original P f) (original P f) i (U.names.ρ 1 i)
    1 (U.point (paint P f) z.val) := by
  have u := U.valid (paint P f) z.val
  rw [MonoidHom.mem_ker.mp z.property] at u
  exact ⟨rfl,u,U.checked _ z.val i⟩

theorem profile (h : Set.EqOn x.val (U.point (paint P f) z.val) (part V i)) :
    U.profiles (paint P f) (elt U f i x) =
      Pi.mulSingle i (U.profiles (paint P f) z i) := by
  funext j
  by_cases t : j = i
  · subst j
    rw [Pi.mulSingle_eq_same]
    apply Subtype.ext
    apply Equiv.ext
    intro y
    apply Subtype.ext
    rw [U.value,U.value]
    change slice U f i x y.val = _
    rw [action,if_pos y.property]
    exact h (Or.inr (Finset.mem_singleton.mpr y.property))
  rw [Pi.mulSingle_eq_of_ne t]
  apply Subtype.ext
  apply Equiv.ext
  intro y
  apply Subtype.ext
  change slice U f i x y.val = y.val
  rw [action,if_neg (fun d => t (y.property.symm.trans d))]

end QIso.BatchKeys

