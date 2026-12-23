import Quasigroup.MatrixUnits

/-! The center of a simple matrix block supplies its coefficient
field, independently of any presentation of the block. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.MatrixCenter
open Module Matrix
universe u v w
variable {A : Type u} [Ring A] {K : Type v} [Field K]
    {n : ℕ} [NeZero n]

abbrev Mat (K : Type v) (n : ℕ) := Matrix (Fin n) (Fin n) K
abbrev Z (A : Type u) [Ring A] := ↥(Subring.center A)

omit [NeZero n] in
def scalars (K : Type v) [Field K] (n : ℕ) : K →+* Z (Mat K n) :=
  (scalar (Fin n)).codRestrict (Subring.center _) fun x => by
    change scalar (Fin n) x ∈ Set.center (Mat K n)
    rw [Matrix.center_eq_range]
    exact ⟨x,rfl⟩

def scalarEquiv (K : Type v) [Field K] (n : ℕ) [NeZero n] : K ≃+* Z (Mat K n) := by
  apply RingEquiv.ofBijective (scalars K n)
  refine ⟨(scalars K n).injective,?_⟩
  rintro ⟨x,h⟩
  change x ∈ Set.center (Mat K n) at h
  rw [Matrix.center_eq_range] at h
  obtain ⟨c,rfl⟩ := h
  exact ⟨c,rfl⟩

variable (E : A ≃+* Mat K n)

def read : Z A ≃+* K :=
  (Subring.centerCongr E).trans (scalarEquiv K n).symm

theorem identifies (x : Z A) : E x.val = scalar (Fin n) (read E x) := by
  have t := (scalarEquiv K n).apply_symm_apply (Subring.centerCongr E x)
  exact congrArg Subtype.val t.symm

include E in
theorem field : IsField (Z A) := by
  let e := read E
  refine ⟨⟨0,1,fun h => zero_ne_one ((map_zero e).symm.trans
    ((congrArg e h).trans (map_one e)))⟩,mul_comm,?_⟩
  intro x hx
  have nx := (map_ne_zero_iff e e.injective).mpr hx
  exact ⟨e.symm (e x)⁻¹,e.injective (by rw [map_mul,e.apply_symm_apply,mul_inv_cancel₀ nx,map_one])⟩

def own : letI := (field E).toField; A ≃ₐ[Z A] Mat (Z A) n := by
  letI := (field E).toField
  let e := E.trans (read E).symm.mapMatrix
  refine AlgEquiv.ofRingEquiv (f := e) ?_
  intro c
  change (read E).symm.mapMatrix (E c.val) = _
  rw [identifies,RingEquiv.mapMatrix_apply]
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.scalar_apply,Matrix.algebraMap_eq_diagonal]
  simp [Matrix.scalar_apply,Matrix.algebraMap_eq_diagonal,h]

end QIso.MatrixCenter
