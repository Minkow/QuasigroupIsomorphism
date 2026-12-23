import Quasigroup.AffineProgram
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Filter the algebra by right ideals supported on the first k
rows. This works for every subalgebra of a matrix ring. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Rows
open MulOpposite
universe u v w t
variable {R : Type u} [Ring R] {F : Type v} [Field F] {m : ℕ}
    (ρ : R →+* Matrix (Fin m) (Fin m) F)
    {M : Type w} [AddCommGroup M] [Module Rᵐᵒᵖ M]

def firstRows (k : ℕ) : Submodule Rᵐᵒᵖ Rᵐᵒᵖ where
  carrier := {r | ∀ i : Fin m, k ≤ i.val → ∀ j, ρ r.unop i j = 0}
  zero_mem' := by simp
  add_mem' {r s} hr hs i hi j := by
    rw [unop_add,map_add,Matrix.add_apply,hr i hi,hs i hi,add_zero]
  smul_mem' a r hr i hi j := by
    rw [smul_eq_mul,unop_mul,map_mul,Matrix.mul_apply]
    exact Finset.sum_eq_zero (fun l _ => by rw [hr i hi,zero_mul])

theorem last (r : Rᵐᵒᵖ) : r ∈ firstRows ρ m :=
  fun i hi => (Nat.not_le_of_lt i.isLt hi).elim

theorem empty (faithful : Function.Injective ρ) {r : Rᵐᵒᵖ} (h : r ∈ firstRows ρ 0) :
    r = 0 := by
  apply unop_injective
  apply faithful
  rw [unop_zero,map_zero]
  exact Matrix.ext fun i j => h i (Nat.zero_le _) j

theorem one_less (i : Fin m) {r s : Rᵐᵒᵖ}
    (hr : r ∈ firstRows ρ (i.val+1)) (hs : s ∈ firstRows ρ (i.val+1))
    (same : ρ r.unop i = ρ s.unop i) : r-s ∈ firstRows ρ i.val := by
  intro j hj l
  rw [unop_sub,map_sub,Matrix.sub_apply]
  rcases Nat.eq_or_lt_of_le hj with e|e
  · rw [← Fin.ext e,same,sub_self]
  rw [hr j e,hs j e,sub_self]

def addRows (N : Submodule Rᵐᵒᵖ M) (x : M) (k : ℕ) :=
  N ⊔ (firstRows ρ k).map (LinearMap.toSpanSingleton Rᵐᵒᵖ M x)

theorem old (N : Submodule Rᵐᵒᵖ M) (x : M) (k : ℕ) :
    N ≤ addRows ρ N x k := le_sup_left

theorem express {N : Submodule Rᵐᵒᵖ M} {x y : M} {k : ℕ} :
    y ∈ addRows ρ N x k ↔ ∃ r ∈ firstRows ρ k, y - r • x ∈ N := by
  rw [addRows,Submodule.mem_sup]
  constructor
  · rintro ⟨z,hz,_,⟨r,hr,rfl⟩,rfl⟩
    exact ⟨r,hr,by rw [LinearMap.toSpanSingleton_apply,add_sub_cancel_right]; exact hz⟩
  rintro ⟨r,hr,t⟩
  exact ⟨_,t,_,⟨r,hr,rfl⟩,sub_add_cancel _ _⟩

end QIso.Gluing.Rows
