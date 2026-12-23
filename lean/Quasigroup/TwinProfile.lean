import Quasigroup.TwinExhibit

/-! Recognition data for a single marginal. A compatible transport
is needed only if an isomorphism of the two simple quotients is found. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Twins
open Subgroup Moving Signed Parabolic Parabolic.Side Detection Tensor
universe u v w t i j
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {R : Subgroup A} {S : Subgroup B} {p : ℕ} [Fact p.Prime] {m n L k : ℕ}
  {X : Type t} [AddCommGroup X] [Module (ZMod p) X]
  {Y : Type j} [AddCommGroup Y] [Module (ZMod p) Y]

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 620000

variable {q : ℕ} {ρ : A →* AddAut X} {σ : B →* AddAut Y}

structure Profile (p : ℕ) [Fact p.Prime] {A : Type v} [Group A]
    {X : Type t} [AddCommGroup X] [Module (ZMod p) X] (ρ : A →* AddAut X)
    (m q k : ℕ) where
  R : Subgroup A
  normal : R.Normal
  quasi : Quasi R
  price : R.index ≤ q
  big : q*q < (center R).index
  small : Nat.card (center R) ≤ k
  U : Subgroup R
  bound : U.index ≤ k
  gen : Generators U
  data : Axis.{v,i} p U m
  slot : Slot data (ρ.comp (R.subtype.comp U.subtype))

namespace Profile
variable (F : Profile.{v,t,i} p ρ m q k) (H : Profile.{w,j,i} p σ m q k)

structure Transport (α : (F.R ⧸ center F.R) ≃* (H.R ⧸ center H.R)) where
  e : F.R ≃* H.R
  lifts : Pair.Lifts α e
  slot : Slot F.data
    (σ.comp (H.R.subtype.comp (e.toMonoidHom.comp F.U.subtype)))

variable [Finite G] [Finite A] [Finite B] (T : Pair G A B)

def cut : Step G (T.both F.R H.R) (q*q) :=
  Step.inside _ (T.price.trans (Nat.mul_le_mul F.price H.price))

def pair : Pair (T.both F.R H.R) F.R H.R :=
  T.large F.normal H.normal F.quasi H.quasi
    ((Nat.mul_le_mul F.price H.price).trans_lt F.big)
    ((Nat.mul_le_mul F.price H.price).trans_lt H.big)

end Profile

end QIso.Twins
