import Quasigroup.FibreLinkPlan

/-! Existence of the two elementary services. These choices prove semantic consistency only. They carry no efficiency claim. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLink
open Glue Active Equiv Short Schreier Records
universe u
variable {I J H G : Type u} [Group H] [Group G]
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17300

namespace Matrix
variable [Finite G] (R : Matrix G I J)

def slice (r : G) (L : List G) (i : I) (j : J) : Set G :=
  {g | g ∈ coset r (groupOf L) ∧ R.edge i j g}

omit [Finite G] in
theorem closed (r : G) (L : List G) (i : I) (j : J) :
    Consistency.Closed (R.slice r L i j) := by
  rintro x ⟨u,m⟩ y ⟨v,p⟩ z ⟨w,q⟩
  refine ⟨?_,R.merge q p m⟩
  obtain ⟨a,h,rfl⟩ := mem_coset.mp u
  obtain ⟨b,k,rfl⟩ := mem_coset.mp v
  obtain ⟨c,t,rfl⟩ := mem_coset.mp w
  exact mem_coset.mpr ⟨a*b⁻¹*c,(groupOf L).mul_mem
    ((groupOf L).mul_mem h ((groupOf L).inv_mem k)) t,by group⟩

def semantic : Query G I J := fun r S i j =>
  (Classical.choice (FibreLeaf.small _ (R.closed r S i j))).state

theorem sound : R.Sound R.semantic := fun r S i j =>
  (Classical.choice (FibreLeaf.small _ (R.closed r S i j))).ok

end Matrix

namespace Palette
variable {X : Type u} [MulAction G X] (S : List G) (D : List X) (c d : X → Bool)

theorem closed (h : Stable S D) : Consistency.Closed {g | Color S D c d g} := by
  rintro x ⟨u,m⟩ y ⟨v,p⟩ z ⟨w,q⟩
  have yz := (groupOf S).mul_mem ((groupOf S).inv_mem v) w
  refine ⟨(groupOf S).mul_mem ((groupOf S).mul_mem u ((groupOf S).inv_mem v)) w,?_⟩
  intro l hl
  have hm := h _ yz _ hl
  rw [mul_assoc,mul_smul,←m _ hm,p _ hm,←mul_smul,mul_inv_cancel_left,q _ hl]

variable [Finite G]

def semantic (G : Type u) [Group G] [Finite G] (m : ℕ) : Palette G m where
  ask _ _ _ S D c d := if h : Stable S D then
    (Classical.choice (FibreLeaf.small _ (closed S D c d h))).state else none
  ok := by
    intro X _ _ S D h _ c d
    rw [dif_pos h]
    exact (Classical.choice (FibreLeaf.small _ (closed S D c d h))).ok

end Palette

end QIso.FibreLink

