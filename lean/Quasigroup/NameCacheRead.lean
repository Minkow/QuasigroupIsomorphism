import Quasigroup.NameCacheGate
import Quasigroup.NameLiftAdvance

/-! Couple the separate row-query algorithm to the exact coset returned by a comparison, including intermediate parameters which may fail later. -/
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
open NameLift NameBoard
variable {P : G → Prop} {R : G → I → J → Prop} {b : Range G}
    [Fintype I] [Fintype J] (F : b.Way X Y) (A : Rows I X) (B : Rows J Y)

def Reads (T : Track P R n) (run : G → Option (Graph I J)) : Prop :=
  match T with
  | .dead _ => True
  | .live d r => ∀ (g : G) (p : d.has g), ∃ k, run g = some k ∧ k.view = r.way.map g p

variable (v : F.Extends A B P R) (run : G → Option (Graph I J))
  (good : ∀ (g : G) (p : b.has g), run g = prepare A B (F.map g p))

include good in
theorem read_ok (s : State G) (ok : (reply s).Correct (F.aligns A B)) (len : Compact n s) :
    Reads (F.read A B v s ok len) run := by
  cases s with
  | none => trivial
  | some z =>
    obtain ⟨u,S⟩ := z
    intro g p
    have h := (ok g).mpr p
    obtain ⟨t,h⟩ := h
    exact ⟨_,(good g t).trans (accepted A B _ h),rfl⟩

variable [Finite G] {l : List Axis.{u}} (a : NameBoard.Model G l n)
    (w : NameBoard.Ready n c ε) (law : KnownBoard.Laws.{u} c)

include good in
theorem advance_ok [Fintype X] [DecidableEq X] (cap : Nat.card X ≤ NameBoard.limit n ε)
    (left : Nat.card I ≤ 2^(2*costLog n)) (right : Nat.card J ≤ 2^(2*costLog n)) :
    Reads (F.advance a w law A B v cap left right).data run :=
  read_ok F A B v run good _ _ _
end QIso.NameCache

