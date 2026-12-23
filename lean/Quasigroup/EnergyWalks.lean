import Quasigroup.EnergyPrune

/-! Count four-step walks by their middle point. The label of a walk is a tuple of four popular sums whose alternating sum is the endpoint difference. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Energy
open Finset
universe u v w t
variable {A : Type u} [AddCommGroup A]
  (S T : Finset A) (τ : ℝ)

variable (y u v : A)

def walks :=
  ((joining S T τ y u v) ×ˢ (S ×ˢ S)).filter fun q =>
    q.2.1 ∈ bridge S T u q.1 ∧ q.2.2 ∈ bridge S T v q.1

def paths (q : A × A × A) :=
  ((q.2.1+u,q.2.1+q.1),(q.2.2+q.1,q.2.2+v))

def code (t : (A × A) × (A × A)) := (t.1.1 - t.1.2) + (t.2.1 - t.2.2)
def codes := (T ×ˢ T) ×ˢ (T ×ˢ T)

theorem walks_eq :
    num (walks S T τ y u v) = ∑ z ∈ joining S T τ y u v,
      num (bridge S T u z) * num (bridge S T v z) := by
  rw [walks, layer _ (S ×ˢ S) (fun z q => q.1 ∈ bridge S T u z ∧ q.2 ∈ bridge S T v z)]
  refine sum_congr rfl fun z _ => ?_
  rw [← num_product]
  congr 1
  ext ⟨x,w⟩
  simp only [mem_filter,mem_product]
  exact and_iff_right_of_imp (fun e =>
    ⟨(mem_filter.mp e.1).1,(mem_filter.mp e.2).1⟩)

theorem lower (q : 0 ≤ τ) :
    num (joining S T τ y u v)*τ^2 ≤ num (walks S T τ y u v) := by
  rw [walks_eq]
  apply many
  intro z e
  obtain ⟨a,b⟩ := (mem_filter.mp e).2
  rw [pow_two]
  exact mul_le_mul (le_of_not_gt a) (le_of_not_gt b) q (num_zero _)

theorem decode : Function.Injective (paths u v) := by
  rintro ⟨z,x,w⟩ ⟨z',x',w'⟩ t
  simp only [paths,Prod.mk.injEq] at t
  have hx := add_right_cancel t.1.1
  have hw := add_right_cancel t.2.2
  subst x'
  exact Prod.ext (add_left_cancel t.1.2) (Prod.ext rfl hw)

theorem upper :
    num (walks S T τ y u v) ≤ freq (codes T) code (u-v) := by
  refine num_inj (paths u v) ?_ (decode u v).injOn
  rintro ⟨z,x,w⟩ e
  obtain ⟨h,k⟩ := (mem_filter.mp e).2
  obtain ⟨a,b⟩ := (mem_filter.mp h).2
  obtain ⟨c,d⟩ := (mem_filter.mp k).2
  refine mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_product.mpr ⟨a,b⟩,mem_product.mpr ⟨d,c⟩⟩,?_⟩
  dsimp only [paths,code]
  abel

end QIso.Energy

