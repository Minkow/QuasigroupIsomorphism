import Quasigroup.FibreLinkSolve
import Quasigroup.FibreActionSift
import Quasigroup.FibreLeafSmall
import Quasigroup.PartialTransport

/-! Sift on the carried faithful base. Shorten every positive answer, including the initial table and the recursive pivot answers. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLink
open Glue Active Equiv Short Schreier Records
universe u
variable {I J H G : Type u} [Group H] [Group G]
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17300
open FibreAction
variable (A : Board G)

def member : G → List G → Bool :=
  letI := A.action
  letI := A.labels.dec
  Sims.member A.labels.entries A.degree

theorem member_iff (h : A.Based) (g : G) (L : List G) :
    member A g L = true ↔ g ∈ groupOf L := by
  letI := A.action
  letI := A.labels.dec
  exact Sims.decides le_rfl (A.base h) g L

def reduce (s : State G) := Soluble.shrink (member A) s

theorem small [Finite G] (h : A.Based) (s : State G) :
    2^FibreLift.width (reduce A s) ≤ Nat.card G := by
  cases e : reduce A s with
  | none => simpa only [FibreLift.width,pow_zero] using (show 1 ≤ Nat.card G from Nat.card_pos)
  | some p =>
    obtain ⟨r,L⟩ := p
    exact Soluble.short_reply (member_iff A h) s e

namespace Matrix
variable {R : Matrix G I J} (T : Query G I J)

def shorten : Query G I J := fun r L i j => reduce A (T r L i j)

theorem retained (h : A.Based) (q : R.Sound T) : R.Sound (shorten A T) :=
  fun r L i j g => (q r L i j g).trans
    (Soluble.shrink_eq (member_iff A h) _ _).symm

end Matrix

end QIso.FibreLink

