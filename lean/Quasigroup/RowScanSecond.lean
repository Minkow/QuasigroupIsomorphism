import Quasigroup.RowScanRefine
import Quasigroup.RowScanFreeze

/-! From first-subgroup generators to the wide cut. The traversal sees only frozen row predicates. It pays the relative index and keeps a generating list of logarithmic length. -/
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
variable {X : Type u} [MulAction G X] [DecidableEq X] (V : List X)

def second (d : ℕ) (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (law : PrimitiveLaw.{u,u,u} p c) (sur : Function.Surjective π)
    (gen : groupOf S = (Family.large W p l).comap π) :=
  let T := freeze F π A U m O B S vol room law sur gen
  refineList V m gen (accept F π vol room law T) (p^((costLog d+(l+6))*d))

variable [Finite Y] (base : Sims.Base (⊤ : Subgroup W) U)
    (deg : ∀ i, Nat.card (F.Q i).X + Nat.card Y ≤ m)
    [Finite X] (init : Sims.Base (⊤ : Subgroup G) V) (xs : Nat.card X ≤ m)
include vol room law sur ok ker wide cap good gen base deg init xs

theorem second_exact :
    let R := second F π A U m O B S V d vol room law sur gen
    let H := (Family.large W p l).comap π
    ∃ M : WideCut G p d l, Gluing.Patch.Covers (M.cut.domain.subgroupOf H) R.1 ∧
      R.1.length * H.index ≤ M.cut.domain.index ∧
      groupOf R.2 = M.cut.domain ∧ 2^R.2.length ≤ Nat.card G := by
  obtain ⟨M,h⟩ := freeze_exact F vol room law π sur ok ker wide cap A U m O B good S gen base deg
  have sub : M.cut.domain ≤ (Family.large W p l).comap π := by
    rw [show (Family.large W p l).comap π = domain p l G from preimage l sur ker]
    exact M.below_first
  exact ⟨M,refine_exact V m gen init xs sub h M.index⟩

end QIso.RowScan

