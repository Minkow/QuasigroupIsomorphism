import Quasigroup.TwinMaxFixed
import Quasigroup.CyclicExtract

/-! A linear section always gives a representative of the quotient map. Its equivariance is required only after projection. Both halves share one cyclic seed. -/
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

open CyclicScan
namespace Slots
variable (C : Axis.{v,i} p A m) (ρ : A →* AddAut X) (U : Generators A)

def split (p : ℕ) [Fact p.Prime] [Module (ZMod p) X] (D : Submodule (ZMod p) X) :
    (X ⧸ D) →ₗ[ZMod p] X :=
  (D.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr D.mkQ_surjective)).choose

theorem split_eq (D : Submodule (ZMod p) X) (z : X ⧸ D) :
    D.mkQ (split p D z) = z :=
  LinearMap.congr_fun (D.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr D.mkQ_surjective)).choose_spec z

def lift (q : MaxImage C ρ U) : Slot C ρ := by
  letI := C.action
  letI : DistribMulAction A X := DistribMulAction.compHom _ ρ
  letI := above (fixed ρ U p) (part ρ U p).stable
  let D := fixed ρ U p
  refine ⟨D,fun g x a => (fixed_all ρ U x).mp a g,
    (split p D).toAddMonoidHom.comp q.fn,?_,?_⟩
  · intro x
    obtain ⟨z,e⟩ := q.onto (D.mkQ x)
    exact ⟨z,(split_eq D (q.fn z)).trans e⟩
  intro g z
  change D.mkQ (split p D (q.fn (g • z))) = D.mkQ (g • split p D (q.fn z))
  rw [split_eq,q.law,upper_eq D (part ρ U p).stable,split_eq]

def first : C.I :=
  Classical.choice (Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 15) C.size))

def origin : C.space := seed C.K (first C)

theorem generates :
    letI := C.action
    Spans A (origin C) := by
  letI := C.action
  letI : Nontrivial C.I := Fintype.one_lt_card_iff_nontrivial.mp
    (lt_of_lt_of_le (by decide : 1 < 15) C.size)
  exact C.roots.cyclic (first C)

end Slots

end QIso.Twins
