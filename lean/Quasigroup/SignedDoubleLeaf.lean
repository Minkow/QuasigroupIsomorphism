import Quasigroup.SignedTogether

/-! Two-factor terminal flag. There is no flag or abelianization among
the inputs, and each size bound charges only two vectors in one factor. -/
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
  (h : HasRoots F form C) (E : Reserve C J i j)
  (h' : HasRoots F' form' C') (E' : Reserve C' J' i' j')
  (left : Independent G (V I K) (V I' K')) (right : Independent G (V I' K') (V I K))
  (v : Idle F (V I' K')) (w : Idle F' (V I K))
  (cap : Nat.card (V I K)^2 ≤ cost) (cap' : Nat.card (V I' K')^2 ≤ cost) (unit : p ≤ cost)
  (price : (F.region form J ⊔ F'.region form' J').index ≤ idx)
  (dim : finrank (ZMod p) M ≤ n)

def double_flag : Tail (blind_stable ρ M) n cost idx := by
  have rest : ∀ g ∈ F.region form J ⊔ F'.region form' J', Anchored K i j g := by
    rw [sup_comm]
    exact idle_anchor w E
  let L := h.family E p rest cap
  let D := h'.family E' p (idle_anchor (form := form) (J := J) (form' := form')
    (F' := F') v E') cap'
  apply (L.join D).flag price unit _ dim
  intro g a f b
  exact independent_blocks T T' left right R₀ q r E.disjoint E'.disjoint
    (joined_regions v w E.inside E'.inside a)
    (joined_regions v w E.included E'.included b)


end QIso.Signed
