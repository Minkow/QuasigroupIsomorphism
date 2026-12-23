import Quasigroup.AxisProductCut

/-! The left group surjects onto precisely the retained action image. Its product with the original soluble kernel covers the whole preimage of the natural cut. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisProduct
open Gluing Tensor AxisSteps Subgroup Separation InnerLayer SliceLift
universe u v w t i j
variable {G : Type u} [Group G] {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {L : Type v} [Group L] {ρ : G →* L}
    {a b m p : ℕ} {pn : ι → ℕ} (d : Chart π pn a b)
    (central : ⁅finalPart G a,π.ker⁆ ≤ ρ.ker)
set_option maxHeartbeats 1180000
set_option synthInstance.maxSize 8300

variable [Finite G] [Fintype ι]

variable (E : Subgroup (∀ i, Covering π a i))
set_option synthInstance.maxHeartbeats 150000

def view : left d central E →* E.map (motion d central) :=
  (ρ.comp ((source E).subtype.comp (left d central E).subtype)).codRestrict _ (by
    intro x
    obtain ⟨w,k,_,e⟩ := (left_parts d central E x).2
    exact ⟨w,k,e⟩)

theorem view_val (x : left d central E) : (view d central E x).val = ρ x.val.val := rfl

theorem full : Function.Surjective (view d central E) := by
  rintro ⟨_,w,k,rfl⟩
  obtain ⟨x,_,e⟩ := admit d central E w k
  exact ⟨x,Subtype.ext e⟩

theorem aligned (x : source E) :
    ∃ y : left d central E, π y.val.val = π x.val := by
  obtain ⟨w,k,h⟩ := (show π x.val ∈ E.map (natural π a) from x.property)
  obtain ⟨y,e,_⟩ := admit d central E w k
  exact ⟨y,e.trans h⟩

def split : Pair (left d central E) (right E) := by
  choose y e using aligned d central E
  refine ⟨fun x => (y x,⟨(y x).val⁻¹*x,?_⟩),fun x => (mul_inv_cancel_left _ _).symm⟩
  rw [right_mem,MonoidHom.mem_ker,Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv,e,inv_mul_cancel]

theorem commute (x : left d central E) (y : right E) :
    Commute (ρ x.val.val) (ρ y.val.val) := by
  rw [←commutatorElement_eq_one_iff_commute,←map_commutatorElement]
  exact MonoidHom.mem_ker.mp (central (commutator_mem_commutator (left_parts d central E x).1
    ((right_mem E _).mp y.property)))

end QIso.AxisProduct

