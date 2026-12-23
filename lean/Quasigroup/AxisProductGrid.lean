import Quasigroup.AxisProductErase
import Quasigroup.AxisProductExpand

/-! A homomorphism from each tested special linear factor to the matched rows. Distinct slots commute even for coincident row indices. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisProduct
open Gluing Tensor AxisSteps Subgroup Separation InnerLayer SliceLift
universe u v w t i j
variable {G : Type u} [Group G] {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {V : Type u} [AddCommGroup V] [DistribMulAction G V]
    {a b m p : ℕ} {pn : ι → ℕ} (d : Design π pn a b)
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

variable [Fact p.Prime] [IsSolvable π.ker] (large : 256*(b+1)^3 < a)
open Planes.PlanarSL
set_option maxHeartbeats 2220000
set_option synthInstance.maxHeartbeats 220000
local notation "End" => AddMonoid.End

abbrev Cell (p a : ℕ) [Fact p.Prime] := SL (ZMod p) (Fin (SliceLift.width a))

def probe (p a : ℕ) [Fact p.Prime] : Cell p a := Planes.PlanarSL.single (first a) (turn (ZMod p) p)

theorem generates (p a : ℕ) [Fact p.Prime] : NormalTest (probe p a) := by
  let b : Fin (SliceLift.width a) := ⟨1,lt_of_lt_of_le (by decide : 1 < 3) (width_spec a).1⟩
  exact plane_normal (F := ZMod p) (p := p) (show b ≠ first a from fun e => (by decide : 1 ≠ 0) (congrArg Fin.val e))

def lane (j : Fin 3) (i : Match pn p) : Cell p a →* Row pn p (Covering π a) :=
  (MonoidHom.mulSingle (fun t : Match pn p => Covering π a t.val) i).comp
    ((slot d.data large i.val i.property).comp (MonoidHom.mulSingle (fun _ => Cell p a) j))

omit [Finite G] [Fintype ι] [IsSolvable π.ker] in
theorem independent_slots {j k : Fin 3} (n : j ≠ k) (i t : Match pn p) (x y : Cell p a) :
    Commute (lane d large j i x) (lane d large k t y) := by
  by_cases h : i = t
  · subst t
    exact ((Pi.mulSingle_commute (f := fun _ : Fin 3 => Cell p a) n x y).map
      (slot d.data large i.val i.property)).map
      (MonoidHom.mulSingle (fun u : Match pn p => Covering π a u.val) i)
  exact Pi.mulSingle_commute (f := fun u : Match pn p => Covering π a u.val) h _ _

omit [Finite G] [Fintype ι] [IsSolvable π.ker] in
theorem lane_value (j : Fin 3) (i : Match pn p) :
    fill pn p (Covering π a) (lane d large j i (probe p a)) = sign d large j i :=
  fill_one pn p (Covering π a) i (slot d.data large i.val i.property (SliceLift.letter p a j))

end QIso.AxisProduct

