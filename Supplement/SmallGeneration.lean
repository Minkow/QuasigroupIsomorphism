import Supplement.IsometryPivot

/-!
# Generation by isometries of displacement rank at most two
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Isometry
open Module Submodule Polar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}

def smallSet (O : Model K V) : Set (fullGroup O) := {g | Small g.val}

theorem mem_fixed (g : fullGroup O) (x : V) :
    x ∈ LinearMap.ker (delta g.val) ↔ g.val x = x := by
  rw [LinearMap.mem_ker,delta_apply,sub_eq_zero]

theorem inverse_fixes (r g : fullGroup O) (x : V) :
    (r⁻¹ * g).val x = x ↔ g.val x = r.val x :=
  r.val.symm_apply_eq

theorem increase [Finite V] (g : fullGroup O) (n : g ≠ 1) :
    ∃ r ∈ smallSet O, LinearMap.ker (delta g.val) < LinearMap.ker (delta (r⁻¹ * g).val) := by
  obtain ⟨s,m,t,h,x,nx,e⟩ := reduce g.property (fun u => n (Subtype.ext u))
  let r : fullGroup O := ⟨s,m⟩
  refine ⟨r,t,lt_of_le_not_ge ?_ ?_⟩
  · intro y hy
    have k := (mem_fixed g y).mp hy
    rw [mem_fixed,inverse_fixes,k]
    exact (h y k).symm
  intro le
  apply nx
  apply (mem_fixed g x).mp
  apply le
  rw [mem_fixed,inverse_fixes]
  exact e.symm

theorem generates [Finite V] (O : Model K V) : Subgroup.closure (smallSet O) = ⊤ := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  let dim (g : fullGroup O) := finrank K (LinearMap.ker (delta g.val))
  have le (g : fullGroup O) : dim g ≤ finrank K V := Submodule.finrank_le _
  apply top_unique
  intro g hg
  clear hg
  generalize h : finrank K V - dim g = n
  induction n using Nat.strong_induction_on generalizing g with
  | h n ih =>
    by_cases t : g = 1
    · rw [t]
      exact Subgroup.one_mem _
    obtain ⟨r,hr,m⟩ := increase g t
    have lt : dim g < dim (r⁻¹*g) := Submodule.finrank_lt_finrank_of_lt m
    have a := ih (finrank K V - dim (r⁻¹*g)) (by have := le (r⁻¹*g); omega) (g := r⁻¹*g) rfl
    have b := (Subgroup.closure (smallSet O)).mul_mem (Subgroup.subset_closure hr) a
    rwa [mul_inv_cancel_left] at b

theorem commute (g h : fullGroup O)
    (orth : ∀ x y, O.B (delta g.val x) (delta h.val y) = 0) : Commute g h := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  have a := fixed_of_orth g.property (delta h.val x) (fun z => orth z x)
  have b := fixed_of_orth h.property (delta g.val x) (fun z => O.B.flip_zero (orth x z))
  rw [delta_apply,map_sub] at a b
  change g.val (h.val x) = h.val (g.val x)
  rw [sub_eq_iff_eq_add.mp a,sub_eq_iff_eq_add.mp b]
  abel

end QIso.Supplement.Isometry
