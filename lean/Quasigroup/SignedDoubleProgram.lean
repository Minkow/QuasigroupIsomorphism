import Quasigroup.SignedProgram
import Quasigroup.SignedCompileTwo
import Quasigroup.SignedWideJoin
import Quasigroup.SignedBases

/-! Assemble both independent factors before solving any restricted
cocycle. The input may contain more than the elementary group on either side. -/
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

def HasRoots.program_two (h : HasRoots F form Set.univ) (h' : HasRoots F' form' Set.univ)
    (v : Silent F (V I' K')) (w : Silent F' (V I K)) (top : F.D ⊔ F'.D = ⊤)
    (half : form = false → ∀ g ∈ F.D, ∀ d, Preserves K I d g)
    (half' : form' = false → ∀ g ∈ F'.D, ∀ d, Preserves K' I' d g)
    (size : 15 ≤ Fintype.card I) (size' : 15 ≤ Fintype.card I')
    (u : halfRank p I K ≤ m) (u' : halfRank p I' K' ≤ m)
    (R : Section G (X ⊗[ZMod p] Y) M) (q : Onto G (V I K) X) (r : Onto G (V I' K') Y)
    (dim : finrank (ZMod p) M ≤ n) :
    Program.{max u v t j} p G M n (8*m) (limit p m) := by
  let P := chooseSix (by omega : 6 ≤ Fintype.card I)
  let P' := chooseSix (by omega : 6 ≤ Fintype.card I')
  have a := h.restrict (Set.subset_univ (remaining P))
  have b := h'.restrict (Set.subset_univ (remaining P'))
  let H := F.region form (remaining P) ⊔ F'.region form' (remaining P')
  have t : Duo F form (remaining P) F' form' (remaining P') H := ⟨v,w,rfl⟩
  have price := h.wide_two h' P P' (by omega) (by omega) w top half half'
  exact {
    H := H
    price := price.trans (pay_two u u' 17 (by decide))
    test := fun g => Sims.member (bases I K I' K') (Nat.card (V I K × V I' K')) g (a.list++b.list)
    law := a.member_two b w top
    leaf := t.compile_two h h' top size size' u u' R q r dim }

end QIso.Signed
