import Quasigroup.QuotientScanPrepare
import Quasigroup.RowScanSecond

/-! Run the second search and keep the action. The old search output is the first component by reduction. The numerical hypotheses enter only through the correctness proof. -/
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
variable {X : Type u} [MulAction G X] [DecidableEq X] (V : List X)

structure Output (G : Type u) [Group G] (p l : ℕ) where
  list : List G
  data : Data (domain p l G)

structure Valid (p d l : ℕ) [Fact p.Prime] (R : Output G p l) (M : WideCut G p d l) :
    Prop where
  group : groupOf R.list = M.cut.domain
  detects : ∀ x, R.data.view x = 1 ↔ x.val ∈ M.cut.ambient
  fits : Fits p d R.data
  length : 2^R.list.length ≤ Nat.card G

def finish (d : ℕ) (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (law : PrimitiveLaw.{u,u,u} p c) (sur : Function.Surjective π) (ker : π.ker = core p G)
    (gen : groupOf S = (Family.large W p l).comap π) : Output G p l :=
  let T := prepare F π A U m O B S vol room law sur gen
  let k : domain p l G ≤ (Family.large W p l).comap π := (Finest.preimage l sur ker).ge
  ⟨(refineList V m gen (accept F π vol room law T.1) (p^((costLog d+(l+6))*d))).2,
    T.2.before (inclusion k)⟩

variable [Finite Y] (base : Sims.Base (⊤ : Subgroup W) U)
    (deg : ∀ i, Nat.card (F.Q i).X + Nat.card Y ≤ m)
    [Finite X] (init : Sims.Base (⊤ : Subgroup G) V) (xs : Nat.card X ≤ m)
include sur ok ker wide cap good gen base deg init xs

theorem finished :
    let Z := finish F π A U m O B S V d vol room law sur ker gen
    ∃ M : WideCut G p d l, Valid p d l Z M := by
  obtain ⟨M,h,k,a⟩ := prepared F vol room law π A sur ok ker wide cap U m O B good S gen base deg
  have incl : domain p l G ≤ (Family.large W p l).comap π := (Finest.preimage l sur ker).ge
  obtain ⟨_,_,z,b⟩ := refine_exact V m gen init xs (M.below_first.trans incl) h M.index
  exact ⟨M,z,fun x => k (inclusion incl x),⟨a.length,a.degree,a.zero⟩,b⟩

end QIso.QuotientScan

