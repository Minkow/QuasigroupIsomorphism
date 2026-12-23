import Quasigroup.AxisOrbitLift
import Quasigroup.AxisRankJoint

/-! Count fixed classes by the image of the common centralizer. The estimate involves only a relative index, even if the stabilizer is far from normal. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisOrbit
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {H L R N : Subgroup G}
    {p q r : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 14500
set_option synthInstance.maxHeartbeats 165000

open Cross
variable (H : Subgroup G) [L.Normal] [R.Normal]

namespace Layer
variable (s : Layer N L R)

variable [Finite G] [Fact p.Prime] [Fact q.Prime]
    (prime : IsPGroup p N) (cop : q.Coprime p)
    (t : Fin 3 → H) (tame : Common t q)

open AxisRank

def differences (i : Fin 3) := act (s.action H) (t i) - 1

omit [L.Normal] [R.Normal] [Finite G] [Fact p.Prime] [Fact q.Prime] in
theorem hits (C : Subgroup G) :
    Nat.card ((C.subgroupOf L).map (s.read H)) = (mid H L R).relIndex (L ⊓ C) := by
  rw [←relIndex_ker,s.kernel,←inf_subgroupOf_right C L,relIndex_subgroupOf inf_le_right,inf_comm C]

include prime cop tame in
theorem kernel_bound :
    Nat.card (values (s.differences H t)).ker ≤
      (mid H L R).relIndex (L ⊓ axis H t) := by
  rw [←s.hits H]
  have f (v : (values (s.differences H t)).ker) :
      Multiplicative.ofAdd v.val ∈ ((axis H t).subgroupOf L).map (s.read H) := by
    have h := (joint _ _).mp v.property
    obtain ⟨x,a,b⟩ := s.lift H prime cop t tame
      (v := v.val) (fun i => sub_eq_zero.mp (h i))
    exact ⟨x,b,a⟩
  exact Nat.card_le_card_of_injective (fun v => (⟨_,f v⟩ :
    ((axis H t).subgroupOf L).map (s.read H))) (fun _ _ e =>
      Subtype.ext (congrArg (fun y : ((axis H t).subgroupOf L).map (s.read H) => y.val.toAdd) e))

omit [R.Normal] [L.Normal] [Fact p.Prime] [Fact q.Prime] in
theorem small : Nat.card (s.space H) ≤ H.relIndex N := by
  rw [s.card H]
  refine le_trans ?_ (relIndex_le_of_le_right s.low (H := H) (positive _ _).ne')
  rw [←inf_relIndex_right H L]
  exact relIndex_le_of_le_left le_sup_right (positive _ _).ne'

end Layer

end QIso.AxisOrbit

