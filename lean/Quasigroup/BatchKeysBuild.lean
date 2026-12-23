import Quasigroup.BatchKeysGenerate
import Quasigroup.BatchMemoSearch

/-! Compute the entire initial subgroup using one self-comparison, one cached table at the identity, and one table per retained base generator. Keep the data and the counted calls from the same computation. -/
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
variable (a : BatchWalk.Access G n c ε) (m : BatchWalk.Room α n) (d : Display U)
    (w : NameBoard.Ready n c ε) (top : k ≤ tableZ n ε ^ 6)
    (low : Cap V (original P f) k)
variable [Finite G] (order : Nat.card G ≤ 2^(6*costLog n*costLog n))
    (member : G → List G → Bool) (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)
    (S : List G) (gen : groupOf S = ⊤) (small : BatchSeed.Cap V k)

def rate (n c : ℕ) (ε : ℝ) :=
  NameBoard.budget n (BatchFee.step c) ε +
    ((6*costLog n^2:ℕ):ℝ) * (n * fee n (BatchFee.step c) ε) + n * fee n (BatchFee.step c) ε

structure Supply (U : Family.Base V G) (f : α → D) (k n c : ℕ) (ε : ℝ) where
  keys : List (G × Perm α)
  whole : groupOf keys = U.single (paint P f)
  length : keys.length ≤ 6*costLog n^2 + n*n^k
  amount : ℕ
  paid : (amount:ℝ) ≤ rate n c ε

def build : Supply U f k n c ε := by
  let X := original P f
  have t : sized V X k := BatchAll.source X rfl small
  let p := cap_of_sized X t
  let b := BatchMemo.search U X X a m d w top S order gen t member ok
  let u := image U f a m d order member ok b
  let L := above U f a m d w top p u
  let B := grid U f a m d w top p
  refine ⟨keys U f L ++ pieces U f B,generates U f a m d w top p u,
    count U f a m d w top p u,b.spent + spent U f L + BatchAll.sum U X X 1 B,?_⟩
  rw [Nat.cast_add,Nat.cast_add]
  exact add_le_add (add_le_add b.paid (lifted_cost U f a m d w top p u))
    (table_cost U X X a m d w top p 1)

namespace Supply
variable {U f} (F : Supply U f k n c ε)

def internal : List (U.single (paint P f)) :=
  F.keys.attach.map (fun y => ⟨y.val,by rw [←F.whole]; exact Subgroup.subset_closure y.property⟩)

omit [Fintype α] [Finite G] in
theorem read : F.internal.map (U.single (paint P f)).subtype = F.keys := by
  rw [internal,List.map_map]
  exact List.attach_map_subtype_val _

omit [Fintype α] [Finite G] in
theorem generates : groupOf F.internal = ⊤ := by
  have e := F.whole
  rw [← F.read,groupOf] at e
  have im : {x | x ∈ F.internal.map (U.single (paint P f)).subtype} =
      (U.single (paint P f)).subtype '' {x | x ∈ F.internal} := Set.ext (fun _ => List.mem_map)
  rw [im,← MonoidHom.map_closure] at e
  apply top_unique
  intro x _
  obtain ⟨y,hy,h⟩ := Subgroup.mem_map.mp (e.symm ▸ x.property :
    x.val ∈ (groupOf F.internal).map (U.single (paint P f)).subtype)
  exact Subtype.ext h ▸ hy

end Supply

end QIso.BatchKeys

