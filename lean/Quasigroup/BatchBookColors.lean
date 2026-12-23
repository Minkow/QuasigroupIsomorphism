import Quasigroup.BatchWalkAccess
import Quasigroup.BatchFeeLedger

/-! Terminal colors are checked only on a bounded invariant list of formal records. No enumeration is requested for the ambient quotient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchBook
open Equiv Short Schreier Glue Records
universe u v w t
variable {G : Type u} [Group G] {X Y T : Type u}
open KnownBoard Clifford PrimeCuts NameBoard
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000

variable [MulAction G X] [DecidableEq X] (a : BatchWalk.Access G n c ε)
    (w : NameBoard.Ready n c ε) (S : List G) (D : List X) (f h : X → Bool)

def finish (inv : Stable S D) (len : D.length ≤ limit n ε) :
    Shot G n (BatchFee.step c) ε := by
  letI := NameBoard.part S D inv
  let t := a.ask S ↥D.toFinset ((NameBoard.part_size D).trans len)
    (ULift.{u} Bool) (fun x => ⟨f x.val⟩) (fun x => ⟨h x.val⟩)
  exact ⟨Sims.push (groupOf S).subtype t.state,t.spent,t.paid.trans (BatchFee.high w)⟩

theorem finish_ok (inv : Stable S D) (len : D.length ≤ limit n ε) :
    (reply (finish a w S D f h inv len).state).Correct (Color S D f h) := by
  letI := NameBoard.part S D inv
  let t := a.ask S ↥D.toFinset ((NameBoard.part_size D).trans len)
    (ULift.{u} Bool) (fun x => ⟨f x.val⟩) (fun x => ⟨h x.val⟩)
  apply Sims.push_subtype t.state (fun g => ∀ x ∈ D, f x = h (g • x))
  intro g
  refine Iff.trans ?_ (t.correct g)
  exact ⟨fun d x => congrArg ULift.up (d _ (List.mem_toFinset.mp x.property)),
    fun d x p => congrArg ULift.down (d ⟨x,List.mem_toFinset.mpr p⟩)⟩

def colors : Shot G n (BatchFee.step c) ε :=
  if p : NameBoard.check S D = true ∧ D.length ≤ limit n ε then
    finish a w S D f h ((NameBoard.check_iff S D).mp p.1) p.2
  else NameBoard.zero _ _ _ _

theorem colors_ok (inv : Stable S D) (len : D.length ≤ limit n ε) :
    (reply (colors a w S D f h).state).Correct (Color S D f h) := by
  rw [colors,dif_pos (And.intro ((NameBoard.check_iff S D).mpr inv) len)]
  exact finish_ok _ _ _ _ _ _ _ _
end QIso.BatchBook

