import Quasigroup.QuotientScanRead
import Quasigroup.QuotientScanWeight
import Quasigroup.RowScanFreeze

/-! Compute both projections of the result from one frozen list. No reconstruction or comparison of abstract simple groups is required. -/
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
variable [Finite G] (sur : Function.Surjective π) (ok : IsSolvable π.ker)
    (ker : π.ker = core p G) (wide : 19 ≤ l) (cap : 8*d ≤ l^2)
    {Y : Type u} [MulAction W Y] [DecidableEq Y]
    (U : List Y) (m : ℕ) (O : Deck I)
    (B : Builder F l) (good : Sound F B)
    (S : List G) (gen : groupOf S = (Family.large W p l).comap π)

@[noinline] def prepare (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (law : PrimitiveLaw.{u,u,u} p c) (sur : Function.Surjective π)
    (gen : groupOf S = (Family.large W p l).comap π) :
    Tests F l × Data ((Family.large W p l).comap π) :=
  let L := keys F π vol room S gen
  let J := pick F A U m L O vol room law
  (collect F A L B vol room law (keys_all F vol room π sur S gen) J,
    Data.pack (block F π A vol room law) J)

variable [Finite Y] (base : Sims.Base (⊤ : Subgroup W) U)
    (deg : ∀ i, Nat.card (F.Q i).X + Nat.card Y ≤ m)
include sur ok ker wide cap good gen base deg

theorem prepared :
    let t := prepare F π A U m O B S vol room law sur gen
    ∃ M : WideCut G p d l, (∀ x : (Family.large W p l).comap π,
      accept F π vol room law t.1 x = true ↔ x.val ∈ M.cut.domain) ∧
      (∀ x, t.2.view x = 1 ↔ x.val ∈ M.cut.ambient) ∧ Fits p d t.2 := by
  letI := O.dec
  let L := keys F π vol room S gen
  have a := keys_all F vol room π sur S gen
  obtain ⟨M,h,b⟩ := read F vol room law π A sur ok ker wide cap L a B good _
    (choice F vol room law A U m L O base deg a)
  have n := (representatives F vol room law A U m L O base deg a).sub
  exact ⟨M,h,b,weight F vol room law π A _ (O.once.sublist n)⟩

end QIso.QuotientScan

