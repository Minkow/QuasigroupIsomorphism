import Quasigroup.BatchWalkSolve
import Quasigroup.BatchSeedChoices
import Quasigroup.BatchComparison
import Quasigroup.FamilyRecords

/-! Use one carrier for both ends after pulling the target back. Batch names and old points are common. Only the multiplication and unary colors depend on the end. -/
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

structure Side (α D : Type u) where
  tab : Table α
  ink : α → D

namespace Side
def paint (M : Side α D) : Paint α (fun _ : Unit => 1) D := fun _ t => M.ink (t 0)

theorem eq (M N : Side α D) (f : α → α) (A : Set α) :
    Respects M.paint N.paint f A ↔ Set.EqOn M.ink (N.ink ∘ f) A :=
  ⟨fun h x e => h () (fun _ => x) (fun _ => e),fun h _ _ e => h (e 0)⟩

end Side

abbrev Root (V : Family P) := Glue.Batch V.label V.zero
abbrev part (V : Family P) (i : V.Names) := V.row {i}

structure Display (U : Family.Base V G) where
  send : G → Perm α
  valid : ∀ g, U.Compatible g (send g)

variable (U : Family.Base V G) (M N : Side α D) (i j : V.Names)

def Good (g : G) (e : Perm α) :=
  U.names.ρ g i = j ∧ U.Compatible g e ∧ Test M.tab N.tab M.paint N.paint e (part V i)

def Allows (g : G) := ∃ e, Good U M N i j g e

theorem image {g : G} {e : Perm α} (ok : Good U M N i j g e) :
    e '' part V i = part V j := by
  rw [part,ok.2.1.maps,ok.1]
end QIso.BatchRoot

