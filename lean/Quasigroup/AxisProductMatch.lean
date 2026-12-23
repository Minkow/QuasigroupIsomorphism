import Quasigroup.AxisProductIndex

/-! Keep only the factors in the coefficient characteristic. The projection is split as a product map, without choosing any section of the original group. -/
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

variable (pn : ι → ℕ) (p : ℕ) (X : ι → Type u) [∀ i, Group (X i)]

abbrev Row (pn : ι → ℕ) (p : ℕ) (X : ι → Type u) := ∀ i : Match pn p, X i.val

def select : (∀ i, X i) →* Row pn p X :=
  Pi.monoidHom (fun i => Pi.evalMonoidHom X i.val)

def fill : Row pn p X →* ∀ i, X i :=
  Pi.monoidHom (fun i => if h : pn i = p then Pi.evalMonoidHom _ (⟨i,h⟩ : Match pn p) else 1)

theorem select_fill (w : Row pn p X) : select pn p X (fill pn p X w) = w := by
  funext i
  simp [select,fill,i.property]

theorem select_onto : Function.Surjective (select pn p X) :=
  fun w => ⟨_,select_fill pn p X w⟩

theorem select_one (i : Match pn p) (x : X i.val) :
    select pn p X (Pi.mulSingle i.val x) = Pi.mulSingle i x := by
  funext j
  change Pi.mulSingle i.val x j.val = (Pi.mulSingle i x : Row pn p X) j
  by_cases h : j = i
  · subst j; rw [Pi.mulSingle_eq_same,Pi.mulSingle_eq_same]
  rw [Pi.mulSingle_eq_of_ne (show j.val ≠ i.val from fun e => h (Subtype.ext e)),
    Pi.mulSingle_eq_of_ne h]

theorem fill_one (i : Match pn p) (x : X i.val) :
    fill pn p X (Pi.mulSingle i x) = Pi.mulSingle i.val x := by
  funext j
  by_cases h : pn j = p
  · have e := congrFun (select_fill pn p X (Pi.mulSingle i x)) ⟨j,h⟩
    have a := congrFun (select_one pn p X i x) ⟨j,h⟩
    exact e.trans a.symm
  have n : j ≠ i.val := fun e => h (e.symm ▸ i.property)
  simp [fill,h,Pi.mulSingle_eq_of_ne n]

theorem erase (i : ι) (h : p ≠ pn i) (x : X i) : select pn p X (Pi.mulSingle i x) = 1 := by
  funext j
  exact Pi.mulSingle_eq_of_ne (show j.val ≠ i from fun e => h (by rw [←e,j.property])) _

end QIso.AxisProduct

