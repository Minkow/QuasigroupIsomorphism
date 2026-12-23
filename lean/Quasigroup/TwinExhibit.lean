import Quasigroup.TwinDisplay
import Quasigroup.TwinList

/-! A generated subgroup and its two slot coordinates on the actual
ambient action. Product generators are mapped into the original group. -/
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
variable {C : Axis.{v,i} p A m} {D : Axis.{w,i} p B m} {f : G →* A} {g : G →* B}
  {ρ : A →* AddAut X} {σ : B →* AddAut Y}

variable [DistribMulAction G X] [DistribMulAction G Y]

open Short

structure Exhibit (p : ℕ) [Fact p.Prime] (G : Type u) [Group G]
    (X : Type t) [AddCommGroup X] [Module (ZMod p) X] [DistribMulAction G X]
    (Y : Type j) [AddCommGroup Y] [Module (ZMod p) Y] [DistribMulAction G Y] (m L : ℕ) where
  H : Subgroup G
  index : H.index ≤ L
  s : List G
  gen : groupOf s = H
  model : Signed.Display.{u,i,t,j} p H X Y m

namespace Step

def together (J : Step G A L) (U : Generators A) {τ : A →* AddAut Y}
    (a : Slot C ρ) (b : Slot C τ)
    (x : ∀ g (v : X), J.fn g • v = ρ g v) (y : ∀ g (v : Y), J.fn g • v = τ g v) :
    Exhibit.{u,t,i,j} p G X Y m L :=
  ⟨J.fn.range,J.price,U.list.map J.fn,U.image _,
    Twins.together J.toDomain a b (by
      intro g v
      exact (congrArg (fun h : G => h • v) (J.toDomain_apply g)).symm.trans (x _ _)) (by
      intro g v
      exact (congrArg (fun h : G => h • v) (J.toDomain_apply g)).symm.trans (y _ _))⟩

def separate (J : Step G (A × B) L) (U : Generators A) (W : Generators B)
    (a : Slot C ρ) (b : Slot D σ)
    (x : ∀ (g : A × B) (v : X), J.fn g • v = ρ g.1 v)
    (y : ∀ (g : A × B) (v : Y), J.fn g • v = σ g.2 v) : Exhibit.{u,t,i,j} p G X Y m L :=
  ⟨J.fn.range,J.price,(U.product W).list.map J.fn,(U.product W).image _,
    (Pair.ofProduct_full J.toDomain).display a b (by
      intro g v
      exact (congrArg (fun h : G => h • v) (J.toDomain_apply g)).symm.trans (x _ _)) (by
      intro g v
      exact (congrArg (fun h : G => h • v) (J.toDomain_apply g)).symm.trans (y _ _))⟩

end Step

end QIso.Twins
