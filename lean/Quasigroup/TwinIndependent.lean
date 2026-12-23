import Quasigroup.TwinProfile

/-! Independent marginals use the product of their respective
coordinate subgroups. No compatibility assertion is needed. -/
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

namespace Profile
variable (F : Profile.{v,t,i} p ρ m q k) (H : Profile.{w,j,i} p σ m q k)
  [Finite G] [Finite A] [Finite B] (T : Pair G A B)
  [DistribMulAction G X] [DistribMulAction G Y]
  (a : Through T.x ρ) (b : Through T.y σ)

variable (full : (F.pair H T).Full)

def rectangle : Step G (F.U × H.U) (q*q*(k*k)) :=
  ((F.cut H T).reindex (((F.pair H T).product full).symm)).chain
    (Step.rectangle _ _ F.bound H.bound)

omit [DistribMulAction G X] [DistribMulAction G Y] in
theorem rect_read (g : F.U × H.U) :
    T.x ((F.rectangle H T full).fn g) = g.1.val.val ∧
    T.y ((F.rectangle H T full).fn g) = g.2.val.val := by
  have d := full.read g.1.val g.2.val
  exact ⟨congrArg Subtype.val d.1,congrArg Subtype.val d.2⟩

def independent : Exhibit.{u,t,i,j} p G X Y m (q*q*(k*k)) := by
  refine (F.rectangle H T full).separate F.gen H.gen F.slot H.slot ?_ ?_
  · intro g v
    rw [a,(F.rect_read H T full g).1]
    rfl
  intro g v
  rw [b,(F.rect_read H T full g).2]
  rfl

theorem independent_size : (F.independent H T a b full).s.length =
    F.gen.list.length + H.gen.list.length := by
  change (((F.gen.product H.gen).list.map _).length : ℕ) = _
  rw [List.length_map,Generators.length]

end Profile

end QIso.Twins
