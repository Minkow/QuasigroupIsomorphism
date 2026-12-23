import Quasigroup.CutRouterStorage

/-! The first factor is read from one table prepared before selecting any section. Multiplication in the source recovers the second factor in the original kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CutRouter
open AxisProduct Gluing Tensor AxisSteps Subgroup Separation InnerLayer SliceLift
universe u v w t i j
variable {G : Type u} [Group G] {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {L : Type v} [Group L] {ρ : G →* L}
    {a b m p : ℕ} {pn : ι → ℕ} (d : Chart π pn a b)
    (central : ⁅finalPart G a,π.ker⁆ ≤ ρ.ker)
set_option maxHeartbeats 1180000
set_option synthInstance.maxSize 8300

variable [Finite G] [Fintype ι] (E : Subgroup (∀ i, Covering π a i))
set_option synthInstance.maxHeartbeats 170000

variable (R : Route π (source E) a)

def first (x : source E) : left d central E :=
  ⟨R.back x,common d central E (R.belongs x)⟩

def second (x : source E) : right E :=
  ⟨(R.back x)⁻¹*x,by
    rw [right_mem,MonoidHom.mem_ker,Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv,
      R.projects,inv_mul_cancel]⟩

def pair : Pair (left d central E) (right E) :=
  ⟨fun x => (first d central E R x,second E R x),
    fun x => (mul_inv_cancel_left (R.back x) x).symm⟩

theorem uniform (x : source E) :
    ((pair d central E R).atG x).1.val = R.back x ∧
    ((pair d central E R).atG x).2.val = (R.back x)⁻¹*x := ⟨rfl,rfl⟩

end QIso.CutRouter

