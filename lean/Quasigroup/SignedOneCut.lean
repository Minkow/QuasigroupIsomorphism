import Quasigroup.SignedAssemble
import Quasigroup.SignedSix
import Quasigroup.SignedChoice

/-! The tail for a single ambient factor needs no separate access,
choice of marks, index witness, or presentation inside the subgroup. -/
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
variable {F : Component s I G} {form : Bool} {n cost idx : ℕ}
  {F' : Component s' I' G} {form' : Bool} {C' : Set I'} {i' j' : I'}

variable [Finite G] [Finite K] [Finite M]

def HasRoots.one_cut (h : HasRoots F form Set.univ)
    (P : Fin 6 ↪ I) (room : 9 ≤ Fintype.card I)
    {ρ : F.region form (remaining P) →* (Module.End (ZMod p) W)ˣ}
    (ch : Chart ρ K (whole (remaining P) pos))
    (R₀ : Section G (X ⊗[ZMod p] Y) M) (q : Onto G (V I K) X)
    (r : Onto G (V I K) Y)
    (cap : Nat.card (V I K)^2 ≤ cost) (unit : p ≤ cost)
    (budget : Nat.card (V I K)^6 ≤ idx) (dim : finrank (ZMod p) M ≤ n) :
    Tail (blind_stable ρ M) n cost idx := by
  let T := h.access (apart P) (fun g => F.outside g.property)
    (fun m g => (F.regular g.property).half m) ch
  have hr := h.restrict (Set.subset_univ (remaining P))
  exact one_flag T R₀ q r (hr.descend le_rfl) (space P room) (F.total _ _)
    cap unit budget dim

end QIso.Signed
