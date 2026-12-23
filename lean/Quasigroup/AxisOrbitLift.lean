import Quasigroup.AxisOrbitFibre

/-! A simultaneous fixed class contains a simultaneous fixed representative. Conjugation is taken in the original group throughout. -/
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

omit [Finite G] [Fact p.Prime] [Fact q.Prime] [R.Normal] in
def conj : MulAction H L :=
  MulAction.compHom L ((MulAut.conjNormal (H := L)).comp H.subtype)

def axis := centralizer (Set.range (H.subtype ∘ t))

include prime cop tame in
theorem lift {v : s.space H} (fix : ∀ i, act (s.action H) (t i) v = v) :
    ∃ x : L, s.put H x = v ∧ x.val ∈ axis H t := by
  letI : MulAction H L := conj H
  let E := {x : L | s.put H x = v}
  have a : ¬ q ∣ Nat.card E := fibre (s.onto H) prime s.low cop (Multiplicative.ofAdd v)
  have b (i) (x : L) : t i • x ∈ E ↔ x ∈ E := by
    have u : Function.Injective (act (s.action H) (t i)) := by
      intro x y e
      have j (z) : act (s.action H) (t i)⁻¹ (act (s.action H) (t i) z) = z := by
        rw [←act_mul,inv_mul_cancel,map_one,AddMonoid.End.one_apply]
      rw [←j x,e,j]
    change act (s.action H) (t i) (s.put H x) = v ↔ s.put H x = v
    exact ⟨fun e => u (e.trans (fix i).symm),fun e => by rw [e,fix]⟩
  obtain ⟨x,h,k⟩ := tame.fixed a b
  refine ⟨x,h,mem_centralizer_iff.mpr ?_⟩
  rintro _ ⟨i,rfl⟩
  exact mul_inv_eq_iff_eq_mul.mp (show (t i).val*x.val*(t i).val⁻¹ = x.val from
    congrArg Subtype.val (k i))

end Layer

end QIso.AxisOrbit

