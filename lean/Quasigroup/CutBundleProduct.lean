import Quasigroup.CutBundleSimple

/-! An exact direct product before recognition, with no lifting hypothesis. The factors are simultaneous images over classes, not prescribed matrix groups. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

open Separation.Extension
variable {I : Type w} {X : I → Type v} [∀ i, Group (X i)] (π : ∀ i, G →* X i)

variable (q : ∀ i, Component (X i)) (onto : ∀ i, Function.Surjective (π i))
    (pf : Perfect (⊤ : Subgroup G))
    (sep : ∀ x y, (∀ i, π i x = π i y) → x = y)

variable {J : Finset I} (e : Choice π J)

include q onto e

include pf in
theorem full_classes : Function.Surjective (sample (bundled π) J) := by
  apply independent_onto (fun j : J => bundled π j.val)
    (fun j => .inr (bundle_simple π q onto pf (e.live _ j.property)))
    (fun j => total_bundle π _)
  intro i j h
  change scalar (bundled π) i.val = scalar (bundled π) j.val at h
  rw [bundled_key π onto,bundled_key π onto] at h
  exact Subtype.ext (e.distinct _ i.property _ j.property h)

include sep in
theorem faithful_classes : Function.Injective (sample (bundled π) J) := by
  intro x y h
  apply sep
  intro i
  by_cases a : scalar π i = ⊤
  · exact (trivial_row π q onto a).elim _ _
  obtain ⟨j,hj,b⟩ := e.covers i a
  exact congrArg (evaluate π j i b.symm) (congrFun h ⟨j,hj⟩)

def decomposition (q : ∀ i, Component (X i)) (onto : ∀ i, Function.Surjective (π i))
    (pf : Perfect (⊤ : Subgroup G)) (sep : ∀ x y, (∀ i, π i x = π i y) → x = y)
    (e : Choice π J) : G ≃* ∀ j : J, Bundle π j.val :=
  MulEquiv.ofBijective (sample (bundled π) J)
    ⟨faithful_classes π q onto sep e,full_classes π q onto pf e⟩

include pf sep in
theorem recovers (i : I) (j : J) (a : scalar π i = scalar π j.val) (x : G) :
    evaluate π j.val i a (decomposition π q onto pf sep e x j) = π i x :=
  rfl

end QIso.Cut

