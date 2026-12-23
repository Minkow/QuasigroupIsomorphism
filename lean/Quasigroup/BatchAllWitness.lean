import Quasigroup.BatchAllTable

/-! Recover a representative of the initial comparison from the stored table. A lookup selects just the first row witness and never consults a fallback. -/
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
variable (d : Display U) (w : NameBoard.Ready n c ε)
   (top : k ≤ tableZ n ε ^ 6) (left : Cap V M k) (right : Cap V N k)

variable {U M N} {g : G}

def fromTable (B : TableOf U M N g n c ε) (h : all U M N g) :
    {p : Perm α // Checked U M N g p} := by
  let f := fun i => (B.get i).maps.head ((B.get i).found.mpr (h i))
  have t : ∀ i, U.Compatible g (f i).val := fun i => (f i).property.2.1
  let p := Family.Base.patch (p := fun i => (f i).val) t
  refine ⟨NameCache.freeze p,?_⟩
  rw [NameCache.freeze_eq]
  exact ⟨Family.Base.patch_ok t,fun i =>
    (f i).property.2.2.congr (Family.Base.agreement t i)⟩

structure Witness (U : Family.Base V G) (M N : Side α D) (g : G) (n c : ℕ) (ε : ℝ) where
  perm : Perm α
  ok : Checked U M N g perm
  spent : ℕ
  paid : (spent:ℝ) ≤ n * fee n (BatchFee.step c) ε

def extract (h : all U M N g) : Witness U M N g n c ε :=
  let B := table U M N a m d w top left g
  let e := fromTable B h
  ⟨e.val,e.property,sum U M N g B, table_cost U M N a m d w top left g⟩

end QIso.BatchAll

