import Quasigroup.NameCacheRead
import Quasigroup.NameRoundsLoop

/-! The algorithm for a requested parameter visits the successive row lists just once and keeps the most recent table. No intermediate range has to be searched. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameCache
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts
universe u v w t
variable {G : Type u} [Group G] {I J X Y : Type u} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 17000
set_option synthInstance.maxHeartbeats 310000
open NameLift NameBoard NameRounds Geometry Outline
variable {α β V W : Type u} [Fintype α] [Fintype β] {P : Table α} {Q : Table β}
  {j : ℕ} [Add V] [Add W] [Fintype V] [Fintype W] (A : Profile P V) (B : Profile Q W)
  (t : V ≃+ W)

def replay (x : AddAut V) : (k : ℕ) → Option (Graph (Index A k) (Index B k))
  | 0 => prepare (first A) (first B) (sumCongr (Equiv.refl PUnit) (cross t x).toEquiv)
  | j+1 => (replay x j).bind (fun T => prepare (later A j) (later B j) (change T.view))

abbrev query (j : ℕ) := fun x => replay A B t x j

variable {l : List Axis.{u}} (a : NameBoard.Model (AddAut V) l n) (w : NameBoard.Ready n c ε)
    (law : Laws.{u} c) (h : Bounds A B n)
    (S : List (AddAut V)) (gen : groupOf S = ⊤)

theorem start_ok :
    Reads (beginAt A B t a w law h S gen).data (query A B t 0) := by
  unfold beginAt
  dsimp only
  apply advance_ok
  intro g p
  rfl

theorem step_ok (s : Prefix A B t j n) (ok : Reads s (query A B t j)) :
    Reads (refineOnce A B t a w law h s).data (query A B t (j+1)) := by
  cases s with
  | dead f => trivial
  | live b r =>
    unfold refineOnce
    apply advance_ok
    intro g p
    obtain ⟨k,eq,e⟩ := ok g p
    unfold query at *
    rw [replay,eq,Option.bind_some,e]
    rfl

theorem loop_ok (j : ℕ) :
    Reads (loop A B t a w law h S gen j).data (query A B t j) := by
  induction j with
  | zero => exact start_ok A B t a w law h S gen
  | succ j ih => exact step_ok A B t a w law h _ ih
end QIso.NameCache

