import Quasigroup.BatchBookBound
import Quasigroup.PartialTransport

/-! Two translated records are equal exactly when the quotient of their translation parameters belongs to a single precomputed coset of the full base group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchMemo
open Equiv Short Schreier Glue Records
universe u v w t
variable {G : Type u} [Group G] {X Y T : Type u}
open KnownBoard Clifford PrimeCuts NameBoard
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
open BatchBook

variable (A : Relation G T) (member : G → List G → Bool)
    (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)

def accepts (g : G) : State G → Bool
  | none => false
  | some (r,L) => member (r⁻¹*g) L

include ok in
theorem accepts_iff (g : G) (s : State G) :
    accepts member g s = true ↔ (reply s).denotes g := by
  rcases s with _ | ⟨r,L⟩
  · exact iff_of_false Bool.false_ne_true (fun h => h)
  exact ok _ _

def Covers (f : T → T → State G) :=
  ∀ x y, (reply (f x y)).Correct (A.allows x y)

variable (f : T → T → State G) (h : Covers A f)
include ok h

theorem correct (x y : G × T) :
    accepts member (y.1⁻¹*x.1) (f x.2 y.2) = true ↔ A.equivalent x y :=
  (accepts_iff member ok _ _).trans ((h x.2 y.2 _).symm)

def eqTest : DecidableEq A.Class :=
  @Quotient.decidableEq _ A.classes (fun x y =>
    decidable_of_iff _ (correct A member ok f h x y))

theorem compare (g u : G) (x y : T) :
    letI := eqTest A member ok f h
    decide (A.tag g x = A.tag u y) = accepts member (u⁻¹*g) (f x y) := by
  letI := eqTest A member ok f h
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans ((A.tag_eq g u x y).trans
    (correct A member ok f h (g,x) (u,y)).symm))

end QIso.BatchMemo

