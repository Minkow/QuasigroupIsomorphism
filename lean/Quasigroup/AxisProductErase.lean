import Quasigroup.AxisProductFullRows
import Quasigroup.AxisProductLetters

/-! The motion factors through just the matched rows. The new cut has the same action image as the chosen subgroup of their product. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisProduct
open Gluing Tensor AxisSteps Subgroup Separation InnerLayer SliceLift
universe u v w t i j
variable {G : Type u} [Group G] {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {V : Type u} [AddCommGroup V] [DistribMulAction G V]
    {a b m p : ℕ} {pn : ι → ℕ} (d : Chart π pn a b)
    (central : ⁅finalPart G a,π.ker⁆ ≤ (additiveRep G V).ker)
set_option maxHeartbeats 1180000
set_option synthInstance.maxSize 8300

variable [Finite G] [Fintype ι]

variable (B : Subgroup (Row pn p (Covering π a)))
set_option synthInstance.maxHeartbeats 150000

open Mixed
variable {J : Type t}
local notation "Aut" => (AddMonoid.End V)ˣ

variable (quiet : ∀ i, p ≠ pn i → component π a i ≤ (additiveRep G V).ker)

def action (p : ℕ) := (motion d central).comp (fill pn p (Covering π a))

include quiet in
theorem through : (action d central p).comp (select pn p _) = motion d central := by
  apply MonoidHom.pi_ext
  intro i w
  rw [MonoidHom.comp_apply]
  by_cases h : pn i = p
  · rw [action,MonoidHom.comp_apply,select_one pn p _ ⟨i,h⟩,fill_one]
  rw [erase pn p _ i (Ne.symm h),map_one,silent central d quiet i (Ne.symm h)]

include quiet in
theorem same : (extend B).map (motion d central) = B.map (action d central p) := by
  rw [←through d central quiet,←map_map,extend,map_comap_eq_self_of_surjective (select_onto pn p _)]

def asMatched (x : left d central (extend B)) : B.map (action d central p) :=
  ⟨(view d central (extend B) x).val, (same d central B quiet).le (view d central (extend B) x).property⟩

def target : left d central (extend B) →* B.map (action d central p) where
  toFun := asMatched d central B quiet
  map_one' := Subtype.ext (map_one (additiveRep G V))
  map_mul' x y := Subtype.ext (map_mul (additiveRep G V) x.val.val y.val.val)

theorem target_act (x : left d central (extend B)) (v : V) :
    letI := units V
    x • v = target d central B quiet x • v := rfl

end QIso.AxisProduct

