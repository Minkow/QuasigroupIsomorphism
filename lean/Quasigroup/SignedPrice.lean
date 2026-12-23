import Quasigroup.SignedSilence
import Quasigroup.SignedIndexOmitted
import Quasigroup.SignedDoubleLeaf

/-! The removal of exactly two marker indices costs at most the
sixth power of the number of vectors. Charge independent factors separately. -/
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

def Remains (C J : Set I) (i j : I) :=
  J.Nonempty ∧ ∀ k ∈ C, k ∉ J → k = i ∨ k = j

omit [Module (ZMod p) K] in
theorem after_two [Finite K] (h : HasRoots F form C) (E : Reserve C J i j)
    (done : Remains C J i j) :
    (F.region form J).relIndex (F.region form C) ≤ Nat.card (V I K)^6 := by
  obtain ⟨k,u⟩ := done.1
  let f := fun t : Bool => if t then i else j
  have win (l : I) (hl : l ∈ C) (ne : l ∉ J) : ∃ t, f t = l := by
    rcases done.2 l hl ne with rfl|rfl
    · exact ⟨true,rfl⟩
    exact ⟨false,rfl⟩
  have t := h.region_index E.inside u f win
  rw [←pow_mul,show Nat.card Bool = 2 from Nat.card_eq_fintype_card.trans Fintype.card_bool] at t
  exact t

omit [Module (ZMod p) K] [Module (ZMod p) K'] in
theorem independent_commute (w : Idle F' (V I K)) :
    ∀ a ∈ F.region form C, ∀ b ∈ F'.region form' C', a*b = b*a := by
  exact fun _ ha _ hb => F.central (F.sub _ _ ha) (w _ (F'.sub _ _ hb))

omit [Module (ZMod p) K] [Module (ZMod p) K'] in
theorem combined_price [Finite G] [Finite K] [Finite K']
    (h : HasRoots F form C) (E : Reserve C J i j) (done : Remains C J i j)
    (h' : HasRoots F' form' C') (E' : Reserve C' J' i' j') (done' : Remains C' J' i' j')
    (w : Idle F' (V I K)) (top : F.region form C ⊔ F'.region form' C' = ⊤) :
    (F.region form J ⊔ F'.region form' J').index ≤
      Nat.card (V I K)^6 * Nat.card (V I' K')^6 := by
  have t := (join_index (independent_commute w) _ _).trans
    (Nat.mul_le_mul (after_two h E done) (after_two h' E' done'))
  rwa [top,Subgroup.relIndex_top_right] at t


end QIso.Signed
