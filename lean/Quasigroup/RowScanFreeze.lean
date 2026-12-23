import Quasigroup.RowScanCorrect

/-! Combine projected generators, the projective kernel scan, scalar reconstruction and row preparation. The resulting list is independent of any subsequent membership query. -/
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
open FlagScan Finest
variable {G : Type u} [Group G] [Finite G] (π : G →* W) (sur : Function.Surjective π)
    (ok : IsSolvable π.ker) (ker : π.ker = core p G) (wide : 19 ≤ l) (cap : 8*d ≤ l^2)
    {Y : Type u} [MulAction W Y] [DecidableEq Y]
    (A : ∀ i, Deck (F.Q i).X) (U : List Y) (m : ℕ) (O : Deck I)
    (B : Builder F l) (good : Sound F B)
    (S : List G) (gen : groupOf S = (Family.large W p l).comap π)

@[noinline] def freeze (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (law : PrimitiveLaw.{u,u,u} p c) (sur : Function.Surjective π)
    (gen : groupOf S = (Family.large W p l).comap π) : Tests F l :=
  let L := keys F π vol room S gen
  let J := pick F A U m L O vol room law
  collect F A L B vol room law (keys_all F vol room π sur S gen) J

variable [Finite Y] (base : Sims.Base (⊤ : Subgroup W) U)
    (deg : ∀ i, Nat.card (F.Q i).X + Nat.card Y ≤ m)
include vol room law sur ok ker wide cap good gen base deg

theorem freeze_exact :
    ∃ M : WideCut G p d l, ∀ x : (Family.large W p l).comap π,
    accept F π vol room law (freeze F π A U m O B S vol room law sur gen) x = true ↔
      x.val ∈ M.cut.domain := by
  letI := O.dec
  let L := keys F π vol room S gen
  have e := keys_all F vol room π sur S gen
  exact correct F vol room law A L e π B sur ok ker wide cap good _
    (choice F vol room law A U m L O base deg e)

end QIso.RowScan

