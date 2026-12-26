import Supplement.Recognition.Flag
import Supplement.Recognition.DerivedRoot

/-!
# Point stabilizers in the polar action are local

On a fixed test vector, the root element can move away from any
prescribed two-space through the line. This gives the strict size
bound even over the field of two elements.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

abbrev PolarPoint (O : Model K V) := Point K (Singular O)

theorem polar_admits (O : Model K V) : Admits (Derived O) (Singular O) :=
  fun g _ h => h.image (inside O g.property)

variable {O : Model K V} (X : PolarPoint O)

theorem line_self : X.line ≤ perp O.B X.line := by
  intro x hx y hy
  obtain ⟨a,rfl⟩ := X.coord hx
  obtain ⟨b,rfl⟩ := X.coord hy
  rw [O.B.scale_left,O.B.scale,X.good.1,mul_zero,mul_zero]

abbrev RootGroup := flagGroup (Derived O) (line_self X)

theorem in_roots {g : Derived O} {z : V} (h : O.B X.vec z = 0)
    (a : ∀ v, g.val v = v + step O X.vec z v) : g ∈ RootGroup X := by
  refine ⟨?_,?_,?_⟩
  · intro v _ y m
    obtain ⟨c,rfl⟩ := X.coord m
    rw [a,add_sub_cancel_left,O.B.scale,O.B.flip_zero (step_orth O X.vec z X.good.1 h v),mul_zero]
  · intro v m
    rw [a,add_sub_cancel_left,step,O.B.flip_zero (m _ X.mem),zero_smul,zero_add]
    exact X.line.smul_mem _ X.mem
  intro v m
  obtain ⟨c,rfl⟩ := X.coord m
  rw [a,add_sub_cancel_left,mem_bot,step_scale,step_zero O _ _ X.good.1 (O.B.flip_zero h),
    smul_zero]

variable [Finite K] [Finite V] (hi : 11 ≤ finrank K V)
include hi

theorem root_escapes {v : V} (b : O.B X.vec v ≠ 0) (U : Submodule K V)
    (l : X.line ≤ U) (d : finrank K U ≤ 4) :
    ∃ g : RootGroup X, g.val.val v - v ∉ U := by
  obtain ⟨z,h⟩ := extend_singular hi O U d
  have t := O.B.flip_zero (h.orth _ (l X.mem))
  obtain ⟨g,e⟩ := derived_root (by omega) X.good h.good t
  refine ⟨⟨g,in_roots X t e⟩,?_⟩
  change g.val v - v ∉ U
  rw [e,add_sub_cancel_left,step]
  intro m
  have k := U.sub_mem m (U.smul_mem (O.s.σ O.s.η * O.B z v) (l X.mem))
  rw [add_sub_cancel_right] at k
  exact h.out (by simpa only [inv_smul_smul₀ b] using U.smul_mem (O.B X.vec v)⁻¹ k)

theorem root_large : 2 < Nat.card (RootGroup X) := by
  letI := Implementer.finiteLinear K V
  obtain ⟨v,k⟩ := O.unit X.nz
  have b : O.B X.vec v ≠ 0 := fun e => one_ne_zero (k.symm.trans (O.B.flip_zero e))
  have d : finrank K X.line ≤ 1 := by rw [X.span_eq]; exact size_line K _
  obtain ⟨g,hg⟩ := root_escapes X hi b X.line le_rfl (by omega)
  let U := X.line ⊔ K ∙ (g.val.val v - v)
  obtain ⟨f,hf⟩ := root_escapes X hi b U le_sup_left
    ((grow X.line _).trans (by omega))
  refine three (x := f) (y := g) (z := 1) ?_ ?_ ?_
  · rintro rfl
    exact hf (Submodule.mem_sup_right (mem_span_singleton_self _))
  · intro t
    apply hf
    rw [t]
    change v-v ∈ U
    rw [sub_self]
    exact U.zero_mem
  intro t
  apply hg
  rw [t]
  change v-v ∈ X.line
  rw [sub_self]
  exact X.line.zero_mem

theorem polar_local {G : Type u} [Group G] [Finite G] (C : Cover (Derived O) G)
    (p : ℕ) [CharP K p] : Local p (stab (C.act (polar_admits O)) X) :=
  C.flag_local _ X p (line_self X)
    ((C.holds_line _ X).perpendicular (inside O)) (root_large X hi)

end QIso.Supplement.Recognition
