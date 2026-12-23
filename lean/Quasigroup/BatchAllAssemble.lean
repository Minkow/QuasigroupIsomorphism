import Quasigroup.BatchAllFamily
import Quasigroup.BatchRootRead

/-! At a fixed base element, read one allowed permutation per batch. Their restrictions on the old subtable coincide. The assembled permutation passes the tests separately. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchAll
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
open BatchRoot
variable [Fintype α] (U : Family.Base V G) (M N : Side α D)
    (i j : V.Names) (a : BatchWalk.Access G n c ε) (m : BatchWalk.Room α n)

variable (w : Display U) {g : G} (h : all U M N g)

def Checked (g : G) (e : Perm α) :=
  U.Compatible g e ∧ ∀ i, Test M.tab N.tab M.paint N.paint e (BatchRoot.part V i)

omit [Fintype α] in
theorem every (g : G) (e : Perm α) (ok : Checked U M N g e) : all U M N g :=
  fun i => ⟨e,rfl,ok.1,ok.2 i⟩

def assembled : {e : Perm α // Checked U M N g e} := by
  let f := fun i => BatchRoot.read a m w g (h i)
  have t : ∀ i, U.Compatible g (f i).val := fun i => (f i).property.2.1
  let p := Family.Base.patch (p := fun i => (f i).val) t
  refine ⟨NameCache.freeze p,?_⟩
  rw [NameCache.freeze_eq]
  exact ⟨Family.Base.patch_ok t,fun i =>
    (f i).property.2.2.congr (Family.Base.agreement t i)⟩

include a m w in
theorem all_iff (g : G) :
    all U M N g ↔ ∃ e, Checked U M N g e := by
  constructor
  · intro e
    exact ⟨_,(assembled U M N a m w e).property⟩
  rintro ⟨e,t⟩
  exact every U M N g e t
end QIso.BatchAll

