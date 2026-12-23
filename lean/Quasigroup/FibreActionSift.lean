import Quasigroup.FibreActionBoard
import Quasigroup.FibrePassInput

/-! Given two faithful finite actions and generators, lift a requested image by a prefix of a single stabilizer chain. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreAction
open Glue Active Equiv
universe u
variable {G H Z : Type u} [Group G] [Group H] [Group Z]
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19000
open Short
namespace Board
variable (A : Board G) (B : Board H)

theorem base (h : A.Based) :
    letI := A.action
    Sims.Base (⊤ : Subgroup G) A.labels.entries := by
  letI := A.action
  intro g _ f
  apply h
  exact Equiv.ext fun x => f x (A.labels.all x)

variable (π : H →* G) (L : List H)

def table : Sims.Lifter H G :=
  letI := A.action
  letI := B.action
  letI := A.labels.dec
  letI := B.labels.dec
  Sims.lifter π A.labels.entries B.labels.entries (A.labels.entries.length+B.labels.entries.length) L

theorem precise (a : A.Based) (b : B.Based) :
    Sims.Exact (A.table B π L) π L := by
  letI := A.action
  letI := B.action
  letI := A.labels.dec
  letI := B.labels.dec
  exact Sims.lifter_exact π _ _ (by rw [alphabet_size,alphabet_size]) (A.base a) (B.base b) L

theorem returns (a : A.Based) (b : B.Based) (full : groupOf L = ⊤)
    (y : G) (h : y ∈ π.range) : π ((A.table B π L).back y) = y := by
  obtain ⟨x,rfl⟩ := h
  exact ((A.precise B π L a b).lift _ ⟨x,by rw [full]; trivial,rfl⟩).2

def sectionMap (a : A.Based) (b : B.Based) (full : groupOf L = ⊤) :
    FibreLift.Section π where
  lift y _ := (A.table B π L).back y
  right := A.returns B π L a b full
end Board
end QIso.FibreAction

