import Quasigroup.SignedTheorem

/-! One or two factors supply the same short-flag interface. The only
remaining group data concern the markers, the index, and their orders. -/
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

open Gluing Module
variable [Finite G] [Finite M] {n k cost : ℕ} (T : Access P s ρ U)
    (T' : Access P' s' ρ U') (R₀ : Section G (X ⊗[ZMod p] Y) M)
    (q : Onto G (V I K) X) (D : Blocks H p cost k)
    (dim : finrank (ZMod p) M ≤ n)

def single_tail (r : Onto G (V I K) Y) (sep : Disjoint J B)
    (big : D.H ≤ piece s U J H) (small : ∀ i, D.a i ∈ piece s U B H) :
    Tail (blind_stable ρ M) n cost k :=
  T.flag (R := q.inflate r R₀) D dim sep big small

def independent_tail (r : Onto G (V I' K') Y)
    (left : Independent G (V I K) (V I' K')) (right : Independent G (V I' K') (V I K))
    (sep : Disjoint J B) (sep' : Disjoint J' B')
    (big : D.H ≤ generated H s U J s' U' J')
    (small : ∀ i, D.a i ∈ generated H s U B s' U' B') :
    Tail (blind_stable ρ M) n cost k := by
  let E : Blocks H p cost k := { D with
    left := generated H s U J s' U' J'
    right := generated H s U B s' U' B'
    generate := by rw [Subgroup.closure_eq]; exact big
    express := by intro j; rw [Subgroup.closure_eq]; exact small j }
  exact E.short (blind_stable ρ M) dim
    (fun _ a _ b => independent_blocks T T' left right R₀ q r sep sep' a b)


end QIso.Signed
