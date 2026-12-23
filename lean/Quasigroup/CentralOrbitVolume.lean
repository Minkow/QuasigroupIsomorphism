import Quasigroup.CentralOrbitCharacters

/-! Choosing representatives injects the elementary quotient into the projected subgroup, even when the original subgroup contains central p-torsion. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CentralOrbit
open Moving Subgroup Separation Separation.Extension
universe u v w
variable {G : Type u} [Group G] {W : Type u} [Group W]
    {π : G →* W} {x y s t : G} {H P : Subgroup W}
    {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 770000

open Detector.Elementary
variable {R B : Subgroup G} (T : Marker p B R s)

variable [Finite R] (z : Central π.ker)

include T z in
theorem indistinguishable {a b : R} (e : π a.val = π b.val) :
    point p a = point p b := by
  have m : (a*b⁻¹).val ∈ π.ker := by
    change π (a.val*b.val⁻¹) = 1
    rw [map_mul,map_inv,e,mul_inv_cancel]
  apply Subtype.ext
  funext c
  change c.val a = c.val b
  have h := still T (x := a*b⁻¹) (mem_center_iff.mp (central_iff.mp z m) _) c
  rw [←inv_mul_cancel_right a b,c.property,h,zero_add]

include T z in
theorem volume [Finite P] (inc : R ≤ P.comap π) :
    Nat.card (Detector.Elementary.Quot p R) ≤ Nat.card P := by
  let f : Detector.Elementary.Quot p R → P :=
    fun a => ⟨π (pick a).val,inc (pick a).property⟩
  refine Nat.card_le_card_of_injective f ?_
  intro a b e
  have h := indistinguishable T z (a := pick a) (b := pick b) (congrArg Subtype.val e)
  rwa [right,right] at h

end QIso.CentralOrbit

