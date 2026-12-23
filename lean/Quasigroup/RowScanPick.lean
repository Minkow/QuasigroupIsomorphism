import Quasigroup.RowScanKernel
import Quasigroup.FlagScanCache

/-! Retain one live coordinate per projective kernel. Compute each ordinary projection kernel once and use the center tests on its generators. -/
set_option autoImplicit false
namespace QIso.RowScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
variable {W I : Type u} [Group W] [Finite W] [Fintype I]
    {p d l c : ℕ} [Fact p.Prime] (F : Family.{u,u,u} W I p)
    (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (law : PrimitiveLaw.{u,u,u} p c)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 870000

open FlagScan
variable {Y : Type u} [MulAction W Y] [DecidableEq Y]
    (A : ∀ i, Deck (F.Q i).X) (U : List Y) (m : ℕ) (L : List (Source F l))


variable (O : Deck I)

def eqRow (l : ℕ) (i : I) : DecidableEq (Row F l i) :=
  FlagScan.Bundle.compare (A i) (fun g x => g.val.val x)
    (fun _ _ h => Subtype.ext (Subtype.ext (AddEquiv.ext (congrFun h))))

def pick (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (law : PrimitiveLaw.{u,u,u} p c) : List I :=
  letI := eqRow F A l
  let K := O.cache (Y := fun _ => List (Source F l)) (kernel F A U m L vol room law)
  Cut.scan (projection F vol room law) L K.get O.entries

variable [Finite Y] (base : Sims.Base (⊤ : Subgroup W) U)
    (deg : ∀ i, Nat.card (F.Q i).X + Nat.card Y ≤ m)
    (gen : groupOf L = ⊤)
include vol room law base deg gen

theorem representatives :
    Cut.Reps O.entries (pick F A U m L O vol room law)
      (Cut.scalar (Cut.read (F.table vol room law))) ⊤ := by
  letI := eqRow F A l
  have h := Cut.scanned (projection F vol room law) (component F vol room law)
    (onto F vol room law) L _ gen (kernel_exact F vol room law A U m L base deg gen) O.entries
  simp only [pick,Deck.cache_eq]
  exact h

theorem choice :
    letI := O.dec
    Cut.Choice (Cut.read (F.table vol room law)) (pick F A U m L O vol room law).toFinset := by
  letI := O.dec
  letI := eqRow F A l
  simp only [pick,Deck.cache_eq]
  exact Cut.choice (projection F vol room law) (component F vol room law)
    (onto F vol room law) L _ gen (kernel_exact F vol room law A U m L base deg gen) O.all
end QIso.RowScan

