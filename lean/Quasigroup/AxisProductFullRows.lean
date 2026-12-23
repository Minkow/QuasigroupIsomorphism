import Quasigroup.AxisProductMatch

/-! Extend a matched cut freely on foreign rows. Its index is exactly that of the matched image, even for a nonnormal coupled cut. -/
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



variable (B : Subgroup (Row pn p (Covering π a)))
set_option synthInstance.maxHeartbeats 155000

def extend (B : Subgroup (Row pn p (Covering π a))) := B.comap (select pn p (Covering π a))

def restrictNatural (π : G →* ∀ i, C i) (a : ℕ) (pn : ι → ℕ) (p : ℕ) :
    Row pn p (Covering π a) →* Row pn p C :=
  (select pn p C).comp ((natural π a).comp (fill pn p (Covering π a)))

theorem restrict_at (w : Row pn p (Covering π a)) (i : Match pn p) :
    restrictNatural π a pn p w i = roof π a i.val (w i) := by
  have e := congrFun (select_fill pn p (Covering π a) w) i
  exact congrArg (roof π a i.val) e

theorem compatible (w : ∀ i, Covering π a i) :
    restrictNatural π a pn p (select pn p _ w) = select pn p C (natural π a w) :=
  funext (restrict_at _)

include d in
theorem image_extend :
    (extend B).map (natural π a) =
      (B.map (restrictNatural π a pn p)).comap (select pn p C) := by
  ext x
  constructor
  · rintro ⟨w,h,rfl⟩
    exact ⟨_,h,compatible w⟩
  rintro ⟨w,h,e⟩
  choose y u using fun i => d.onto_roof i (x i)
  let t (i : ι) := if k : pn i = p then w ⟨i,k⟩ else y i
  have eq : select pn p _ t = w := by
    funext i
    simp [select,t,i.property]
  refine ⟨t,show select pn p _ t ∈ B from eq.symm ▸ h,?_⟩
  funext i
  change roof π a i (t i) = x i
  by_cases k : pn i = p
  · have c := congrFun e ⟨i,k⟩
    rw [restrict_at] at c
    simpa only [t,dif_pos k] using c
  simpa only [t,dif_neg k] using u i

include d in
theorem exact_cost : (source (extend B)).index = (B.map (restrictNatural π a pn p)).index := by
  rw [index d,image_extend d,index_comap_of_surjective _ (select_onto pn p C)]

end QIso.AxisProduct

