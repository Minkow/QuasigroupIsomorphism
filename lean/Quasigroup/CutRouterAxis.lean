import Quasigroup.CutRouterProduct
import Quasigroup.AxisPlanPrice

/-! In a matching coordinate use the retained root list. In each other coordinate use the full list. This realizes precisely the image of the cut. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CutRouter
open AxisPlan AxisProduct SliceLift GridPanel CentralOrbit Separation Parabolic
universe u v w
variable {G : Type u} [Group G] {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {pn : ι → ℕ} [∀ i, Fact (pn i).Prime]
    {a b m p N : ℕ} {k : ι → ℕ} {large : 256*(b+1)^3 < a}
    (d : Chart π pn a b)
    (A : ∀ i, Plan (roof π a i) (pn i) a b (k i) large)
set_option maxHeartbeats 1520000
set_option synthInstance.maxHeartbeats 208000
set_option synthInstance.maxSize 12000

variable (L : ∀ i, Roots (A i).H (k i))

def part (p : ℕ) (i : ι) := if pn i = p then (A i).H else ⊤

def list (p : ℕ) (i : ι) := if pn i = p then (L i).main else (L i).big

theorem lists (p : ℕ) (i : ι) : Short.groupOf (list A L p i) = part A p i := by
  unfold list part
  split
  · exact (L i).subset
  exact (L i).full

include d in
theorem image (p : ℕ) :
    (source (extend (keep A p))).map π = Subgroup.pi Set.univ (part A p) := by
  rw [source,Subgroup.map_comap_eq_self_of_surjective d.full,image_extend d,AxisPlan.projected d]
  ext x
  constructor
  · intro h i _
    change x i ∈ part A p i
    by_cases e : pn i = p
    · rw [part,if_pos e]
      exact h ⟨i,e⟩ trivial
    rw [part,if_neg e]
    exact Subgroup.mem_top _
  rintro h i _
  have m : x i.val ∈ part A p i.val := h i.val trivial
  rw [part,if_pos i.property] at m
  exact m

theorem kernel (p : ℕ) : π.ker ≤ source (extend (keep A p)) := by
  intro x m
  change π x ∈ (extend (keep A p)).map (natural π a)
  rw [MonoidHom.mem_ker.mp m]
  exact Subgroup.one_mem _

end QIso.CutRouter

