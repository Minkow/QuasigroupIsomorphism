import Quasigroup.FlagScanBundle
import Quasigroup.FlagScanReaders

/-! Run the first domain machine with dimensions obtained from the actual basis lists. Equality of permutations and local elements is decided on the corresponding explicit vector tables. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

open Clifford Tensor.Problem Tensor.Problem.NaturalAction
namespace Bundle
variable {W : Type u} [Group W] (B : Bundle p W)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 790000

def compare {X Y : Type u} (E : Deck X) (f : Y → X → X)
    (hi : Function.Injective f) : DecidableEq Y :=
  letI := E.dec
  letI := E.present
  fun a b => decidable_of_iff (f a = f b) hi.eq_iff

def perms : DecidableEq (Equiv.Perm B.I) :=
  compare B.order (fun g x => g x) (fun _ _ h => Equiv.ext (congrFun h))

def elements (i : B.I) : DecidableEq (B.F.Q i).Marginal :=
  compare (B.axes i) (fun g x => g.val x)
    (fun _ _ h => Subtype.ext (AddEquiv.ext (congrFun h)))

local instance labelEq : DecidableEq B.I := B.order.dec
local instance permEq : DecidableEq (Equiv.Perm B.I) := B.perms
local instance pointEq : ∀ i, DecidableEq (B.F.Q i).X := fun i => (B.axes i).dec
local instance eltEq : ∀ i, DecidableEq (B.F.Q i).Marginal := B.elements

variable {X : Type u} [DecidableEq X] [MulAction W X] (U : List X) (A : Deck V)
    (S : List G) (π : G →* W) {m d l q c : ℕ}

def collect (m d l q : ℕ) : List G :=
  letI := A.dec
  cachedMachine B.F U A.vectors m S π B.points B.order.entries
    (fun i => (B.axes i).vectors.length) (fun i => (B.axes i).vectors.get) d l q

variable [Finite G] [Finite W] [Finite X] [Finite V]
    (gen : groupOf S = ⊤) (onto : Function.Surjective π)
    (bg : Sims.Base (⊤ : Subgroup G) A.vectors) (bw : Sims.Base (⊤ : Subgroup W) U)
    (deg : Nat.card X + Nat.card V ≤ m)
    (vol : ∑ i, (B.F.Q i).a ≤ d) (law : PrimitiveLaw.{u,u,u} p c)
    (cheap : needed c d ≤ l^2/2) (large : 8*d ≤ l^2/2)
    (ord : Nat.card G ≤ 2^q) (ker : π.ker = core p G)
include gen onto bg bw deg vol law cheap large ord ker

omit [Module (ZMod p) V] in
theorem collect_exact :
    let R := B.collect U A S π m d l q
    groupOf R = domain p l G ∧ 2^R.length ≤ Nat.card G := by
  letI := A.dec
  have step (dim : B.I → ℕ)
      (e : ∀ i, Module.Basis (Fin (dim i)) (ZMod p) (B.F.Q i).X) :
      let R := SmallMove.machine B.F U A.vectors m S π B.points B.order.entries
        dim (fun i j => e i j) d l q
      groupOf R = domain p l G ∧ 2^R.length ≤ Nat.card G := by
    have eq : dim = fun i => (B.F.Q i).a := by
      funext i
      change dim i = finrank (ZMod p) (B.F.Q i).X
      rw [finrank_eq_card_basis (e i),Fintype.card_fin]
    subst dim
    exact SmallMove.computed_domain B.F U A.vectors m S π B.points B.order.entries
      e gen onto bg bw deg vol B.order.all law cheap large ord ker
  have r := step (fun i => (B.axes i).vectors.length) (fun i => (B.axes i).basis p)
  simp only [Deck.basis_eq] at r
  simpa only [collect,cached_eq] using r

end Bundle

end QIso.FlagScan

