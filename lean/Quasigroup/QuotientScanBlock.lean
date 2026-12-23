import Quasigroup.QuotientScanPack
import Quasigroup.RowScanThrough
import Quasigroup.RowScanPick
import Quasigroup.FlagScanPowers

/-! Represent each selected constituent on its original vector table. The sifting base consists of its prime-field basis. -/
set_option autoImplicit false
namespace QIso.QuotientScan
open Short Subgroup
universe u v w
variable {G H : Type u} [Group G] [Group H]
set_option maxHeartbeats 470000
open Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Finest
open FlagScan RowScan
variable {p d l c : ℕ} [Fact p.Prime] 
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1100000
variable {W I : Type u} [Group W] [Finite W] [Fintype I]
    (F : Family.{u,u,u} W I p)
    (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (law : PrimitiveLaw.{u,u,u} p c)
    (π : G →* W) (A : ∀ i, Deck (F.Q i).X)
include vol room law

def block (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (law : PrimitiveLaw.{u,u,u} p c) (i : I) :
    Data ((Family.large W p l).comap π) where
  C := Row F l i
  view := through F π vol room law i
  X := (F.Q i).X
  fin := (A i).present.finite
  dec := (A i).dec
  points := (A i).vectors
  base := local_base F A i

theorem array_len (i : I) :
    (block F π A vol room law i).points.length = (F.Q i).a := (A i).length p

theorem array_deg (i : I) :
    Nat.card (block F π A vol room law i).X = p^(F.Q i).a := by
  rw [show (F.Q i).a = (A i).vectors.length from ((A i).length p).symm]
  exact (A i).order p

end QIso.QuotientScan

