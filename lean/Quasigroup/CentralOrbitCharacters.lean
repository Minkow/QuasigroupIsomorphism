import Quasigroup.CentralOrbitPower
import Quasigroup.DetectorCost

/-! A finite marker without invariant additive characters has an invertible difference operator on characters. Every fixed element is invisible on the elementary quotient. -/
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

def difference (c : Tests p R) : Tests p R :=
  ⟨fun x => c.val (T.rotate x) - c.val x,by
    intro x y
    dsimp only
    rw [map_mul,c.property,c.property]
    abel⟩

theorem injects : Function.Injective (difference T) := by
  intro c d e
  have f : Homogeneous (fun x => c.val x - d.val x) := by
    intro x y; dsimp only; rw [c.property,d.property]; abel
  apply Subtype.ext
  funext x
  apply sub_eq_zero.mp
  apply T.mix _ f _ x
  intro u
  have a : c.val (T.rotate u) - c.val u = d.val (T.rotate u) - d.val u :=
    congrFun (congrArg Subtype.val e) u
  rw [←sub_add_cancel (c.val (T.rotate u)) (c.val u),a]
  abel

variable [Finite R]

include T in
theorem still {x : R} (h : s*x.val = x.val*s) (c : Tests p R) : c.val x = 0 := by
  obtain ⟨d,rfl⟩ := Finite.surjective_of_injective (injects T) c
  have e : T.rotate x = x := Subtype.ext (mul_right_cancel ((T.twist x).symm.trans h))
  exact sub_eq_zero.mpr (congrArg d.val e)

end QIso.CentralOrbit

