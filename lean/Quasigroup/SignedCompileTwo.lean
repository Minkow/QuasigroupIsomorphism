import Quasigroup.SignedCompileOne
import Quasigroup.SignedTwoFrames
import Quasigroup.SignedTwoCut

/-! Two independent components give one bounded congruence input.
Each component keeps its own field, dimension, and kind of pairing. -/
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

def Duo.compile_two (t : Duo F form (remaining P) F' form' (remaining P') H)
    (h : HasRoots F form Set.univ) (h' : HasRoots F' form' Set.univ)
    (top : F.D ⊔ F'.D = ⊤)
    (size : 15 ≤ Fintype.card I) (size' : 15 ≤ Fintype.card I')
    (u : halfRank p I K ≤ m) (v : halfRank p I' K' ≤ m)
    (R : Section G (X ⊗[ZMod p] Y) M) (q : Onto G (V I K) X) (r : Onto G (V I' K') Y)
    (dim : finrank (ZMod p) M ≤ n) :
    Leaf.{max u v t j} p H M n (8*m) (limit p m) := by
  letI := t.moduleAction
  letI := t.swap.moduleAction
  have a := (restrict_rank (remaining P)).trans u
  have b := (restrict_rank (remaining P')).trans v
  have w : 0 < m := rank_pos (by omega : 1 ≤ Fintype.card I) u
  let T := h.two_cut h' P P' (by omega) (by omega) t.left t.right top t.cover
    (t.firstChart (p := p)) t.secondChart R q r (pay u 2 (by decide)) (pay v 2 (by decide))
    (pay_field m w) (pay_two u v 6 (by decide)) dim
  let A := t.two_frames (p := p) (h.restrict (Set.subset_univ _))
    (h'.restrict (Set.subset_univ _)) (nine P size) (nine P' size')
  refine Leaf.pack A (pay_two a b 3 (by decide)) (two_width a b) ?_ T
  rw [Fintype.card_option,Fintype.card_sum]
  exact static_budget w _ _ (count_bound _ (by omega) u) (count_bound _ (by omega) v)

end QIso.Signed
