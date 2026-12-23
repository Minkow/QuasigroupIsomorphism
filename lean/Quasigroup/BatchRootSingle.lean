import Quasigroup.BatchRootRead
import Quasigroup.BatchFeeRate

/-! A singleton query returns one witnessed point permutation per successful tuple. The table is useful both for obtaining a first witness and for generating the kernel. -/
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

abbrev Maps (U : Family.Base V G) (M N : Side α D) (i j : V.Names) (g : G) :=
  {e : Perm α // Good U M N i j g e}

def get (t : Single U M N i j g n c ε) : Option (Maps U M N i j g) :=
  if h : t.state.isSome = true then
    let m := (first_ok t).mp h
    some ⟨t.supply g m,(t.sound g m).2⟩
  else none

omit [Fintype α] in
theorem got (t : Single U M N i j g n c ε) (p : Has t.state g) :
    ∃ y, get t = some y ∧ y.val = t.supply g p := by
  rw [get,dif_pos ((first_ok t).mpr p)]
  exact ⟨_,rfl,rfl⟩

structure Output (U : Family.Base V G) (M N : Side α D) (i j : V.Names)
    (g : G) (n c : ℕ) (ε : ℝ) where
  maps : List (Maps U M N i j g)
  found : maps ≠ [] ↔ Allows U M N i j g
  spent : ℕ
  cost : (spent : ℝ) ≤ fee n (BatchFee.step c) ε

variable (U M N i j) (d : Display U) (g : G) (w : NameBoard.Ready n c ε)
   (top : k ≤ tableZ n ε ^ 6) (low : Cap V M k)

def fixed : Output U M N i j g n c ε := by
  let L := tries U M N i j a m d g []
  refine ⟨L.filterMap get,?_,BatchRoot.total U M N i j L,
    (paid U M N i j a m d g [] low).trans (BatchFee.product w top)⟩
  constructor
  · intro h
    obtain ⟨x,_⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨_,x.property⟩
  intro h e
  obtain ⟨t,p,q⟩ :=
    (by_tuple U M N i j a m d g [] g).mp ⟨Motion.base _ _,h⟩
  obtain ⟨y,u,_⟩ := got t q
  exact List.not_mem_nil (e ▸ (show y ∈ L.filterMap get from List.mem_filterMap.mpr ⟨t,p,u⟩))
end QIso.BatchRoot

