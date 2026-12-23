import Quasigroup.SignedChoice

/-! No subgroup, orbit or index witness for the marker restriction is
needed when the stated root sets generate the two-factor action. -/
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

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) K]
  {M : Type r} [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M]
attribute [local instance] Tensor.diagonal
local notation "VV" => (V I K ⊗[ZMod p] V I K)

open Congruence
variable {P : Fin 6 ↪ I} {L N : Set (Side × I)}
  {R : Section G (V I K ⊗[ZMod p] V I K) M}
  {H : Subgroup G}
  {W : Type l} [AddCommGroup W] [Module (ZMod p) W]
  {ρ : H →* (Module.End (ZMod p) W)ˣ}

variable {U : Side → Set (Side × I)}

variable {J B C : Set I}

variable {K' : Type t} [Field K'] {I' : Type j} [Fintype I'] [DecidableEq I']
  [DistribMulAction G (V I' K')] {s' : Shape K'} {U' : Side → Set (Side × I')}
  {P' : Fin 6 ↪ I'} {J' B' : Set I'}

variable [Module (ZMod p) K']
  {X : Type i} [AddCommGroup X] [DistribMulAction G X] [Module (ZMod p) X]
  {Y : Type m} [AddCommGroup Y] [DistribMulAction G Y] [Module (ZMod p) Y]

open Gluing Moving Module
variable {F : Component s I H} {form : Bool} {n cost idx : ℕ}
  {F' : Component s' I' H} {form' : Bool} {C' : Set I'} {i' j' : I'}

variable [Finite G] [Finite K] [Finite K'] [Finite M]
  (T : Access P s ρ (profile form C)) (T' : Access P' s' ρ (profile form' C'))
  (R₀ : Section G (X ⊗[ZMod p] Y) M)
  (q : Onto G (V I K) X) (r : Onto G (V I' K') Y)
  (h : HasRoots F form C) (h' : HasRoots F' form' C')
  (left : Independent G (V I K) (V I' K')) (right : Independent G (V I' K') (V I K))
  (v : Idle F (V I' K')) (w : Idle F' (V I K))
  (room : 2 < C.ncard) (room' : 2 < C'.ncard)
  (top : F.region form C ⊔ F'.region form' C' = ⊤)
  (cap : Nat.card (V I K)^2 ≤ cost) (cap' : Nat.card (V I' K')^2 ≤ cost) (unit : p ≤ cost)
  (budget : Nat.card (V I K)^6 * Nat.card (V I' K')^6 ≤ idx)
  (dim : finrank (ZMod p) M ≤ n)

def two_flags : Tail (blind_stable ρ M) n cost idx := by
  let A := Classical.choice (exists_choice room)
  let B := Classical.choice (exists_choice room')
  have e := (combined_price h A.ok A.done h' B.ok B.done w top).trans budget
  exact double_flag T T' R₀ q r h A.ok h' B.ok left right v w cap cap' unit e dim


end QIso.Signed
