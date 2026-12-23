import Quasigroup.FibreLedgerRoom
import Quasigroup.FibreActionSiftCost
import Quasigroup.FibreActionCacheCost

/-! Charge construction of a stabilizer chain at each projection or split, with one orbit table at a split. Multiplication in the input group and later prefix queries are separate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLedger
open Glue Glue.Active Glue.Family Finset
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 17500
open FibrePass Short Schreier Gluing.Patch
variable {X : Type u}
variable (t : Input C X n k)
open FibreAction FibreDrive
variable {M d : ℕ}
def allowance (n k M d : ℕ) :=
  Sims.perBuild (2*M) (2*M*(2*M)) (d + 2*(n*n^k)) +
    M*(M*tourFee M (n*n^k))

variable (D : Frame C M)

def restrictCost := D.A.base.buildReads D.A.full C.proj t.keys

def splitCost (m : C.Ready) (f : C.A.Full) :=
  (D.A.top m f).full.buildReads D.A.full (D.A.cut m f).q t.keys +
    fillTests D.A.aux (extra C)

theorem restrict_bound (h : t.keys.length ≤ d + 2*(n*n^k)) :
    restrictCost t D ≤ allowance n k M d :=
  (D.A.base.budget D.A.full _ t.keys D.joined h).trans (Nat.le_add_right _ _)

theorem split_bound (u : Room C n d) (h : t.keys.length ≤ d + 2*(n*n^k))
    (m : C.Ready) (f : C.A.Full) :
    splitCost t D m f ≤ allowance n k M d := by
  have q : D.A.aux.degree ≤ M := by
    have w := D.A.covers.trans D.paid
    rw [D.A.degree] at w
    omega
  have l := (cost t).trans (u.axis (k := k))
  exact Nat.add_le_add ((D.A.top m f).full.budget D.A.full _ t.keys (D.split m f) h)
    ((fill_bound _ _).trans (Nat.mul_le_mul q (Nat.mul_le_mul q (tourFee_mono q l))))
end QIso.FibreLedger

