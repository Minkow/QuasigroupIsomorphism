import Quasigroup.BatchMemoSpace
import Quasigroup.BatchMemoPrice

/-! Precompute the unrestricted comparisons once. Relative parameter tests use only membership in stored replies. Restricted recursive calls keep their own charges. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchMemo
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
variable [Finite G] (r : G) (S : List G)
  (order : Nat.card G ≤ 2^(6*costLog n*costLog n))

open BatchAll
variable (start : groupOf S = ⊤) (sizeM : sized V M k)
    (member : G → List G → Bool) (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)

def search : BatchAll.Result U M N n c ε := by
  by_cases p : guard V N k = true
  · let x := cap_of_sized M sizeM
    let y := (guard_iff N).mp p
    let A := relation U (side M N)
    let f := ask U M N a m d w top x y
    have tested : A.Correct (BatchBook.erase f) := ask_ok U M N a m d w top x y
    let L := table f S member
    have valid : Covers A (fetch L) := covers A f tested S start member ok
    letI := eqTest A member ok (fetch L) valid
    let b := BatchBook.book A (rows V false) (rows V true) f a w 1 S
    have sub := (Nat.card_le_card_of_injective _ (groupOf S).subtype_injective).trans order
    have h := BatchBook.answer A (rows V false) (rows V true) f tested a w 1 S sub
      (BatchAll.size m false) (BatchAll.size m true)
    refine ⟨b.run.answer,cost L+b.total,fun g => ?_,combined w b h.2 (setup m S member f)⟩
    have e : g ∈ coset 1 (groupOf S) := by
      rw [start]
      exact Subgroup.mem_top _
    exact (family U M N g).symm.trans ((and_iff_right e).symm.trans (h.1 g))
  refine ⟨none,0,Reply.rejected.mpr (fun ⟨g,b⟩ => too_large U M N sizeM p g b),?_⟩
  rw [Nat.cast_zero]
  unfold NameBoard.budget
  positivity

def select : BatchAll.Selection U M N n c ε :=
  let r := search U M N a m d w top S order start sizeM member ok
  let y := pick a m d w top (cap_of_sized M sizeM) r
  ⟨y,r.spent + y.amount,by rw [Nat.cast_add]; exact add_le_add r.paid y.bound⟩

end QIso.BatchMemo

