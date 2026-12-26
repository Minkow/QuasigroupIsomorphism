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
  [Finite K] [Finite V] (hi : 17 ≤ finrank K V) {O : Model K V}
  {x z : V}
include hi in
theorem extend_singular (O : Model K V) (U : Submodule K V) (d : finrank K U ≤ 6) :
    ∃ z, Extends O U z := by
  obtain ⟨z,n,b,q,t⟩ := realize O hi U d 0 0
  exact ⟨z,n,⟨b.trans (origin O).1,q.trans (origin O).2⟩,t⟩

theorem derived_root (room : 7 ≤ finrank K V) (s : Singular O x)
    (t : Singular O z) (h : O.B x z = 0) :
    ∃ g : Derived O, ∀ v, g.val v = v + step O x z v := by
  obtain ⟨P,l,m⟩ := spare O (plane K x z) (by have := plane_size K x z; omega)
  have wx := l x (Submodule.mem_sup_left (mem_span_singleton_self x))
  have wz := l z (Submodule.mem_sup_right (mem_span_singleton_self z))
  have vx := m x (Submodule.mem_sup_left (mem_span_singleton_self x))
  have vz := m z (Submodule.mem_sup_right (mem_span_singleton_self z))
  let w := P.u
  have u : Singular O w := ⟨P.uu,P.qu⟩
  have xw : O.B x w = 0 := O.B.flip_zero wx
  have zw : O.B z w = 0 := O.B.flip_zero wz
  obtain ⟨a,A⟩ := root (show Singular O P.v from ⟨P.vv,P.qv⟩) t vz
  have ax : a.val x = x := by rw [A,step_zero O P.v z vx (O.B.flip_zero h),add_zero]
  have aw : a.val w = w+z := by
    rw [A,step,show O.B P.v w = 1 from P.vu,zw,mul_zero,one_smul,zero_smul,add_zero]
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
