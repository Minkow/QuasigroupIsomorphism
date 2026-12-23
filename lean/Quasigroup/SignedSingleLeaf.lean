import Quasigroup.SignedFamily
import Quasigroup.SignedTail

/-! The detector and marker proofs together give a short flag for one
factor, with its restriction index and the price of two vectors exposed. -/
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

theorem one_region (F : Component s I H) (inc : J ⊆ C) :
    F.region form J ≤ piece s (profile form C) J H := by
  refine Subgroup.closure_mono ?_
  intro g m
  obtain ⟨d,e,i,j,x,u,a,b,t⟩ := F.located inc m
  exact ⟨d,e,i,j,x,u,a,b,t⟩

variable [Finite G] [Finite K] [Finite M]
  (T : Access P s ρ (profile form C)) (R₀ : Section G (X ⊗[ZMod p] Y) M)
  (q : Onto G (V I K) X) (r : Onto G (V I K) Y)
  (h : HasRoots F form C) (E : Reserve C J i j)
  (cap : Nat.card (V I K)^2 ≤ cost) (unit : p ≤ cost)
  (price : (F.region form J).index ≤ idx)
  (dim : finrank (ZMod p) M ≤ n)

def single_flag : Tail (blind_stable ρ M) n cost idx := by
  apply (h.inner E p cap).flag price unit _ dim
  intro g u f v
  exact single T R₀ q r E.disjoint (one_region F E.inside u) (one_region F E.included v)


end QIso.Signed
