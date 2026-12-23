import Quasigroup.AxisFrameCoordinate

/-! Coordinate insertion is functorial. Disjoint index sets give commuting images, also when the small dimensions differ. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.AxisFrame
open Matrix Glue.Frame Module
universe u v w t s
variable {K : Type v} [Field K] {I : Type w}
    {N : Type t} {J : Type s}
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 14600
set_option synthInstance.maxHeartbeats 190000

open Function
variable (K) (e : I ↪ N)

variable {e} (v : J ↪ I)

theorem trans : (coord K e).nest (coord K v) = coord K (v.trans e) := by
  have eq : (coord K e).left.comp (coord K v).left = (coord K (v.trans e)).left := by
    apply LinearMap.ext
    intro x
    funext i
    rw [LinearMap.comp_apply]
    by_cases h : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := h
      rw [at_coord]
      by_cases w : j ∈ Set.range v
      · obtain ⟨k,rfl⟩ := w
        exact (at_coord _ _).trans (at_coord (e := v.trans e) _ _).symm
      rw [outside x w,outside x (e := v.trans e) (by
        rintro ⟨k,m⟩; exact w ⟨k,e.injective m⟩)]
    rw [outside _ h,outside x (e := v.trans e) (by
      rintro ⟨k,m⟩; exact h ⟨v k,m⟩)]
  have ext : ∀ a b : Split K J N, a.pair = b.pair → a = b := by
    rintro ⟨a,d⟩ ⟨b,c⟩ r
    cases r
    rfl
  exact ext _ _ (Prod.ext eq rfl)

variable {K} [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N]
    [Fintype J] [DecidableEq J]

theorem compose (e : I ↪ N) (x : SpecialLinearGroup J K) :
    (coord K e).push ((coord K v).push x) = (coord K (v.trans e)).push x := by
  rw [Split.nested,trans]

theorem disjoint {f : J ↪ N} (far : ∀ i j, e i ≠ f j)
    (x : SpecialLinearGroup I K) (y : SpecialLinearGroup J K) :
    Commute ((coord K e).push x) ((coord K f).push y) := by
  apply Split.commute
  · intro v; funext i
    exact outside v (by rintro ⟨j,r⟩; exact far i j r.symm)
  intro v; funext i
  exact outside v (by rintro ⟨j,r⟩; exact far j i r)

end QIso.AxisFrame

