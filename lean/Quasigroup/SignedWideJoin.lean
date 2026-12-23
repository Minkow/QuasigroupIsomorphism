import Quasigroup.SignedWide
import Quasigroup.SignedSilence

/-! Product index bounds are charged to the original signed spaces.
The two components need not be presented as a Cartesian product. -/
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

variable [Finite G] [Finite K] [Finite K']
omit [Module (ZMod p) K] [Module (ZMod p) K']

omit [Finite G] in
theorem HasRoots.wide_one (h : HasRoots F form Set.univ) (P : Fin 6 ↪ I)
    (room : 7 ≤ Fintype.card I) (full : F.D = ⊤)
    (keep : form = false → ∀ g ∈ F.D, ∀ d, Preserves K I d g) :
    (F.region form (remaining P)).index ≤ Nat.card (V I K)^17 := by
  have t := h.wide_cut P room keep
  rwa [full,Subgroup.relIndex_top_right] at t

theorem HasRoots.wide_two (h : HasRoots F form Set.univ) (h' : HasRoots F' form' Set.univ)
    (P : Fin 6 ↪ I) (P' : Fin 6 ↪ I')
    (room : 7 ≤ Fintype.card I) (room' : 7 ≤ Fintype.card I')
    (w : Silent F' (V I K)) (full : F.D ⊔ F'.D = ⊤)
    (keep : form = false → ∀ g ∈ F.D, ∀ d, Preserves K I d g)
    (keep' : form' = false → ∀ g ∈ F'.D, ∀ d, Preserves K' I' d g) :
    (F.region form (remaining P) ⊔ F'.region form' (remaining P')).index ≤
      Nat.card (V I K)^17 * Nat.card (V I' K')^17 := by
  have t := (join_index (w.commute (F := F)) _ _).trans
    (Nat.mul_le_mul (h.wide_cut P room keep) (h'.wide_cut P' room' keep'))
  rwa [full,Subgroup.relIndex_top_right] at t

end QIso.Signed
