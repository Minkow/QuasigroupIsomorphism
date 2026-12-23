import Quasigroup.QuerySeries

/-! A homomorphism into an explicitly coordinated abelian group
can be solved one coordinate at a time. No field is required. -/
set_option autoImplicit false
namespace QIso.Equations
open Short Glue Schreier
universe u v w r
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
   {R : Type r} [AddCommGroup R] {I : Type w}

variable (τ : G → M) (law : ∀ a b, τ (a*b) = τ a + τ b)

include law in
theorem zero : τ 1 = 0 := by
  have t := law 1 1
  simpa using t

include law in
theorem diff (x y : G) : τ (x⁻¹*y) = τ y - τ x := by
  have h := law x (x⁻¹*y)
  rw [mul_inv_cancel_left] at h
  rw [eq_sub_iff_add_eq,add_comm,←h]

variable (e : M →+ (I → R)) (i : I) (z : M)

def ker : Subgroup G where
  carrier := {g | e (τ g) i = 0}
  one_mem' := by rw [Set.mem_setOf_eq,zero τ law,map_zero,Pi.zero_apply]
  mul_mem' := by
    intro x y hx hy
    change e (τ (x*y)) i = 0
    rw [law,map_add,Pi.add_apply,hx,hy,zero_add]
  inv_mem' := by
    intro x hx
    change e (τ x⁻¹) i = 0
    have h := diff τ law x 1
    rw [mul_one,zero τ law,zero_sub] at h
    rw [h,map_neg,Pi.neg_apply,hx,neg_zero]

include law in
theorem same (x y : G) : x⁻¹*y ∈ ker τ law e i ↔ e (τ y) i = e (τ x) i := by
  change e (τ (x⁻¹*y)) i = 0 ↔ _
  rw [diff τ law,map_sub,Pi.sub_apply,sub_eq_zero]

def goal : Goal G where
  source := ker τ law e i
  accepts g := e (τ g) i = e z i
  cosets x h y := by rw [same,show e (τ x) i = e z i from h]

variable [DecidableEq R] (b : ℕ)

def query : Query G :=
  ⟨fun g => decide (e (τ g) i = 0),fun g => decide (e (τ g) i = e z i),b⟩

theorem scalar [Finite R] (cap : Nat.card R ≤ b) :
    Link (initial ⊤) (goal τ law e i z) (query τ e i z b) := by
  refine ⟨fun _ _ => Subgroup.mem_top _,le_top,fun _ => decide_eq_true_iff,
    fun _ => decide_eq_true_iff,?_⟩
  exact by_values (fun g => e (τ g) i) cap
    (fun x _ y _ h => (same τ law e i y x).mpr h)

def check [Finite R] (cap : Nat.card R ≤ b) :
    Schreier.Filter (fun g => e (τ g) i = e z i) where
  tests := [query τ e i z b]
  works := fun valid s g => (scalar τ law e i z b cap).restricted valid s
    (fun _ _ => Subgroup.mem_top _) g

end QIso.Equations
