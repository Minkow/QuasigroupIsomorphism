import Quasigroup.CliffordAllowance
import Quasigroup.FinestCore

/-! Output of an intrinsic restriction in one characteristic. Only central images of the grouped factors are specified as primitive constituents. Natural realization is not assumed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

open Tensor Tensor.Problem Clifford
variable {I : Type u}
open Gluing Tensor.Problem.NaturalAction

variable {d l c : ℕ}

structure QuasiCut (G : Type u) [Group G] (p d l : ℕ) [Fact p.Prime] where
  I : Type u
  [indices : Fintype I]
  Q : I → Problem.{u,u,u} p
  live : ∀ i, Live (Q i) (p^(l^2))
  irr : ∀ i, (Q i).Irreducible
  prim : ∀ i, Primitive (Q i)
  pos : ∀ i, 0 < (Q i).a
  size : ∑ i, (Q i).a ≤ d
  Y : I → Type u
  [group : ∀ i, Group (Y i)]
  quasi : ∀ i, Moving.Quasi (Y i)
  read : ∀ i, Y i →* retained (Q i) (p^(l^2))
  onto : ∀ i, Function.Surjective (read i)
  central : ∀ i, (read i).ker ≤ center (Y i)
  cut : Cut.Section G (∀ i, Y i)
  intrinsic : cut.domain = domain p l G
  kernel : cut.map.ker.map cut.domain.subtype = core p G
  price : cut.domain.index ≤ p^((costLog d+(l+6))*d)
  reserve : ∀ b : ℕ, cut.domain.index * p^((l+b)*∑ i, (Q i).a) ≤ p^((costLog d+(l+6+b))*d)

attribute [instance] QuasiCut.indices QuasiCut.group

variable [Finite G] {W : Type u} [Group W] [Finite W] [Fintype I]

def from_family (F : Family.{u,u,u} W I p) (vol : ∑ i, (F.Q i).a ≤ d)
    (room : needed c d ≤ l^2) (law : PrimitiveLaw.{u,u,u} p c)
    (φ : G →* W) (onto : Function.Surjective φ) (ok : IsSolvable φ.ker)
    (ker : φ.ker = core p G) : QuasiCut G p d l := by
  let J := (F.ready vol room law).choose
  have e : Cut.Choice (Cut.read (F.table vol room law)) J := (F.ready vol room law).choose_spec
  refine {
    I := J
    Q j := F.Q j.val
    live := F.selected vol room law e
    irr j := F.irr j.val
    prim j := F.prim j.val
    pos j := F.pos j.val
    size := F.volume_chosen vol
    Y j := F.cover vol room law j.val
    quasi := F.quasisimple vol room law e
    read := F.evalMap vol room law
    onto := F.eval_onto vol room law
    central := F.eval_center vol room law
    cut := F.liftClass vol room law e φ onto ok
    intrinsic := preimage l onto ker
    kernel := (F.kernel_exact vol room law e φ onto ok).trans ker
    price := F.lift_cost vol room law e φ onto ok
    reserve := ?_ }
  intro b
  change ((Family.large W p l).comap φ).index * _ ≤ _
  rw [index_comap_of_surjective _ onto]
  exact F.reserve vol room law e b

end QIso.Finest

