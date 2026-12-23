import Quasigroup.RowScanJoin
import Quasigroup.QuotientScanRead
import Quasigroup.RowScanCollect
import Quasigroup.RowScanRebuild

/-! Correctness on the ambient first subgroup. A representative test needs no access to the chosen central extensions, the reference realizations or their index subtypes. -/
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
variable (A : ∀ i, Deck (F.Q i).X) (L : List (Source F l))
    (gen : groupOf L = ⊤)
variable {G : Type u} [Group G] (π : G →* W) (B : Builder F l)
open Finest
variable [Finite G] (sur : Function.Surjective π) (ok : IsSolvable π.ker)
    (ker : π.ker = core p G) (wide : 19 ≤ l) (cap : 8*d ≤ l^2) (good : Sound F B)
include vol room law sur ok ker wide cap good gen

theorem correct [DecidableEq I] (J : List I)
    (e : Cut.Choice (Cut.read (F.table vol room law)) J.toFinset) :
    ∃ M : WideCut G p d l, ∀ x : (Family.large W p l).comap π,
    accept F π vol room law (collect F A L B vol room law gen J) x = true ↔
      x.val ∈ M.cut.domain := by
  obtain ⟨M,h,_⟩ := QuotientScan.read F vol room law π A sur ok ker wide cap L gen B good J e
  exact ⟨M,h⟩

end QIso.RowScan

