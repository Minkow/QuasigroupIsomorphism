import Quasigroup.SignedLeaf
import Quasigroup.SignedActiveChart
import Quasigroup.SignedOneCut
import Quasigroup.SignedOneFrame
import Quasigroup.SignedLimit

/-! Compile a single large classical factor, including the intrinsic
kernel and the static forms. No flag or group index is part of the input. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]


open Gluing Gluing.Patch
attribute [local instance] Tensor.diagonal
variable {K' : Type t} [Field K'] {I' : Type j} [Fintype I'] [DecidableEq I']
  [DistribMulAction G (V I' K')] {s' : Shape K'}
  {F : Component s I G} {C : Set I} {form : Bool} {H : Subgroup G}
  {F' : Component s' I' G} {form' : Bool} {C' : Set I'}

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) K] [Module (ZMod p) K']

open Module Congruence
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
variable [Finite G] [Finite K] [Finite K'] [CharP K p] [CharP K' p]

open Detection Tensor
variable {P : Fin 6 ↪ I} {P' : Fin 6 ↪ I'} {m n : ℕ}
  {M : Type r} [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M] [Finite M]
  {X : Type i} [AddCommGroup X] [DistribMulAction G X] [Module (ZMod p) X]
  {Y : Type m} [AddCommGroup Y] [DistribMulAction G Y] [Module (ZMod p) Y]

def HasRoots.compile_one (h : HasRoots F form Set.univ)
    (P : Fin 6 ↪ I) (size : 15 ≤ Fintype.card I) (bound : halfRank p I K ≤ m)
    (R : Section G (X ⊗[ZMod p] Y) M) (q : Onto G (V I K) X) (r : Onto G (V I K) Y)
    (dim : finrank (ZMod p) M ≤ n) :
    Leaf.{max u v} p (F.region form (remaining P)) M n (8*m) (limit p m) := by
  let C := remaining P
  letI := F.reduced form C
  have u := (restrict_rank C).trans bound
  have w : 0 < m := rank_pos (by omega : 1 ≤ Fintype.card I) bound
  let T := h.one_cut P (by omega) (F.chart (p := p) form C) R q r
    (pay bound 2 (by decide)) (pay_field m w) (pay bound 6 (by decide)) dim
  let A := (h.restrict (Set.subset_univ C)).one_frame (p := p) (nine P size)
  refine Leaf.pack A (pay u 3 (by decide)) ?_ ?_ T
  · rw [block_rank]
    omega
  have a := count_bound form (by omega : 1 ≤ Fintype.card I) bound
  exact a.trans ((show 3*m ≤ 8*m by omega).trans (Nat.le_self_pow (by decide) _))

end QIso.Signed
