import Quasigroup.SignedSeparate

/-! The detection conclusion on sections with either one or two
supporting factors. The original slots may be arbitrary equivariant quotients. -/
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

def generated (H : Subgroup G)
    (s : Shape K) (U : Side → Set (Side × I)) (J : Set I)
    (s' : Shape K') (U' : Side → Set (Side × I')) (J' : Set I') : Subgroup H :=
  Subgroup.closure {g : H | active s U J s' U' J' g.val}

variable (T : Access P s ρ U) (T' : Access P' s' ρ U')
  (left : Independent G (V I K) (V I' K')) (right : Independent G (V I' K') (V I K))
  (R₀ : Section G (X ⊗[ZMod p] Y) M) (q : Onto G (V I K) X)

include T R₀ q
theorem single (r : Onto G (V I K) Y)
    (sep : Disjoint J B) {g f : H} (first : g ∈ piece s U J H)
    (second : f ∈ piece s U B H) :
    Silent (blind ρ M) g f :=
  T.on_blocks (R := q.inflate r R₀) sep first second

include T' left right

theorem independent_blocks (r : Onto G (V I' K') Y) (sep : Disjoint J B)
    (sep' : Disjoint J' B') {g f : H} (first : g ∈ generated H s U J s' U' J')
    (second : f ∈ generated H s U B s' U' B') :
    Silent (blind ρ M) g f := by
  refine Silent.both_sets (blind_stable ρ M) ?_ first second
  intro x hx y hy
  have ax : active s U J s' U' J' x.val := hx
  have ay : active s U B s' U' B' y.val := hy
  have a := side_test T T' left right ax
  have b := side_test T T' left right ay
  exact (a.both_sides (q.inflate r R₀) b).silence (quiet_both sep sep' ax ay)


end QIso.Signed
