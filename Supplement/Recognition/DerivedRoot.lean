import Supplement.Recognition.PolarRoot

/-!
# Root elements as single commutators

Move an auxiliary vector w to w + z while fixing the given line.
The commutator cancels the w contribution.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V] (hi : 35 < finrank K V) {O : Model K V}
  {x z : V}
include hi

theorem extend_singular (O : Model K V) (U : Submodule K V) (d : finrank K U ≤ 14) :
    ∃ z, Extends O U z := by
  obtain ⟨z,n,b,q,t⟩ := realize O hi U d 0 0
  exact ⟨z,n,⟨b.trans (origin O).1,q.trans (origin O).2⟩,t⟩

theorem next_root (t : Singular O z) (h : O.B x z = 0) :
    ∃ w, Singular O w ∧ O.B x w = 0 ∧ O.B z w = 0 ∧
      ∃ a : fullGroup O, a.val x = x ∧ a.val w = w+z := by
  obtain ⟨w,e⟩ := extend_singular hi O (plane K x z) ((plane_size K _ _).trans (by decide))
  have wx := e.orth x (Submodule.mem_sup_left (mem_span_singleton_self x))
  have wz := e.orth z (Submodule.mem_sup_right (mem_span_singleton_self z))
  have n : w ∉ (K ∙ x : Submodule K V) := fun m => e.out (Submodule.mem_sup_left m)
  have k : w+z ∉ (K ∙ x : Submodule K V) := by
    intro m
    have u : w+z ∈ plane K x z := Submodule.mem_sup_left m
    have v : z ∈ plane K x z := Submodule.mem_sup_right (mem_span_singleton_self _)
    exact e.out (by simpa only [add_sub_cancel_right] using (plane K x z).sub_mem u v)
  have v := e.good.add t wz
  obtain ⟨a,ax,aw⟩ := match_fixed O hi n k (v.1.trans e.good.1.symm)
    (v.2.trans e.good.2.symm) (by rw [O.B.add_left,O.B.flip_zero h,add_zero])
  exact ⟨w,e.good,O.B.flip_zero wx,O.B.flip_zero wz,a,ax,aw⟩

theorem derived_root (s : Singular O x) (t : Singular O z) (h : O.B x z = 0) :
    ∃ g : Derived O, ∀ v, g.val v = v + step O x z v := by
  obtain ⟨w,u,xw,zw,a,ax,aw⟩ := next_root hi t h
  obtain ⟨r,l⟩ := root s u xw
  obtain ⟨g,k⟩ := root s t h
  have e : a.val*r.val = (g.val*r.val)*a.val := by
    apply LinearEquiv.ext
    intro v
    change a.val (r.val v) = g.val (r.val (a.val v))
    have b := step_orth O x w s.1 xw (a.val v)
    have c := step_orth O x w (O.B.flip_zero h) zw (a.val v)
    rw [k,l,l,map_add,step_move,ax,aw,step_sum,step_add,step_zero O x z b c,add_zero,add_assoc]
  have eq : ⁅a.val,r.val⁆ = g.val := by
    rw [commutatorElement_def,e]
    group
  refine ⟨⟨g.val,?_⟩,k⟩
  rw [←eq]
  exact Subgroup.commutator_mem_commutator a.property r.property

end QIso.Supplement.Recognition
