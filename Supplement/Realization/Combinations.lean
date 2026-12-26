import Supplement.Recognition.Closure

/-!
# Coefficients of short independent lists

The coordinate arguments use only two or three independent vectors.
They do not require any chosen basis of the ambient space.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Realization
open Module Submodule Polar Isometry Recognition
universe u v
variable {K V W : Type v} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

abbrev Apart (K : Type v) [Field K] [Module K V] (x y : V) : Prop :=
  y ∉ (K ∙ x : Submodule K V)

variable {x y z : V} {a b c d : K} {U : Submodule K V}

theorem out_scale (h : x ∉ U) (n : a ≠ 0) : a • x ∉ U := by
  intro m
  exact h (by simpa only [inv_smul_smul₀ n] using U.smul_mem a⁻¹ m)

theorem Apart.flip (h : Apart K x y) (n : x ≠ 0) : Apart K y x := by
  intro m
  obtain ⟨t,r⟩ := mem_span_singleton.mp m
  have k : t ≠ 0 := fun e => n (by rw [←r,e,zero_smul])
  exact h (mem_span_singleton.mpr ⟨t⁻¹,by rw [←r,inv_smul_smul₀ k]⟩)

theorem Apart.add (h : Apart K x y) : Apart K x (x+y) := by
  intro m
  apply h
  simpa only [add_sub_cancel_left] using (K ∙ x : Submodule K V).sub_mem m (mem_span_singleton_self x)

theorem Apart.nz (h : Apart K x y) : y ≠ 0 := fun e => h (by rw [e]; exact Submodule.zero_mem _)

theorem split_coeff {x y : V} {a b : K} (h : y ∉ U) (m : x ∈ U) {z : V} (n : z ∈ U)
    (t : x + a • y = z + b • y) : a = b ∧ x = z := by
  have e : (a-b) • y = z-x := by
    rw [sub_smul,sub_eq_iff_eq_add]
    rw [add_comm x] at t
    calc
      _ = x + a • y - x := by abel
      _ = z-x + b • y := by rw [add_comm x,t]; abel
  have k : a = b := by
    by_contra r
    exact out_scale h (sub_ne_zero.mpr r) (e.symm ▸ U.sub_mem n m)
  rw [k] at t
  exact ⟨k,add_right_cancel t⟩

theorem Apart.coeff (h : Apart K x y) (n : x ≠ 0)
    (e : a • x + b • y = c • x + d • y) : a = c ∧ b = d := by
  have t := split_coeff h (mem_span_singleton.mpr ⟨a,rfl⟩) (mem_span_singleton.mpr ⟨c,rfl⟩) e
  exact ⟨smul_left_injective K n t.2,t.1⟩

theorem plane_le_of_both (a : x ∈ U) (b : y ∈ U) : plane K x y ≤ U :=
  sup_le ((span_singleton_le_iff_mem _ _).mpr a) ((span_singleton_le_iff_mem _ _).mpr b)

theorem off_line (h : z ∉ plane K x y) : Apart K x z :=
  fun m => h (Submodule.mem_sup_left m)

theorem off_second (h : z ∉ plane K x y) : Apart K y z :=
  fun m => h (Submodule.mem_sup_right m)

theorem off_sum (h : z ∉ plane K x y) : Apart K (x+y) z :=
  fun m => h (((span_singleton_le_iff_mem _ _).mpr
    ((plane K x y).add_mem (plane_L K _ _) (plane_R K _ _))) m)

theorem off_swap (h : z ∉ plane K x y) : z ∉ plane K y x := by
  rwa [plane,sup_comm]

theorem off_rotate (h : z ∉ plane K x y) (b : Apart K x y) : y ∉ plane K x z := by
  intro m
  obtain ⟨i,j,t⟩ := coords m
  by_cases e : j = 0
  · rw [e,zero_smul,add_zero] at t
    exact b (mem_span_singleton.mpr ⟨_,t⟩)
  apply out_scale h e
  rw [←add_sub_cancel_left (i • x) (j • z),t]
  exact (plane K x y).sub_mem (plane_R K _ _) ((plane K x y).smul_mem i (plane_L K _ _))

theorem off_first (h : z ∉ plane K x y) (b : Apart K x y) (n : x ≠ 0) :
    x ∉ plane K y z := off_rotate (off_swap h) (b.flip n)

end QIso.Supplement.Realization
