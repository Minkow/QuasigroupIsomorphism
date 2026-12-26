import Supplement.Recognition.Frames

/-!
# The orbit of the next singular vector

Two singular extensions of the same subspace are connected by
at most two rank-one changes. A nonzero pairing with both vectors
can be prescribed without dividing by two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Isometry Polar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {U W : Submodule K V} {x y : V}

variable [Finite V] [Finite K] (hi : 9 ≤ finrank K V)
include hi in
theorem move_across (d : finrank K W ≤ 2) (a : Extends O W x)
    (b : Extends O W y) (e : O.B y x ≠ 0) :
    ∃ g : Derived O, (∀ w ∈ W, g.val w = w) ∧ g.val x = y := by
  have neq : O.B y x ≠ O.B x x := by rwa [a.good.1]
  obtain ⟨g,h,t,k,s⟩ := move O (b.good.1.trans a.good.1.symm)
    (b.good.2.trans a.good.2.symm) neq
  have z : x - y ≠ 0 := sub_ne_zero.mpr (fun p => neq (by rw [p]))
  have c : finrank K (W ⊔ K ∙ x : Submodule K V) ≤ 3 := (grow W x).trans (by omega)
  obtain ⟨u,r⟩ := cancel_line O hi ⟨g,h⟩ c z s
  exact ⟨u,fun w m => (r w (Submodule.mem_sup_left m)).trans
    (k w ((b.orth _ m).trans (a.orth _ m).symm)),
    (r x (Submodule.mem_sup_right (mem_span_singleton_self x))).trans t⟩

omit [Finite K] in
theorem common_partner (O : Model K V) (a : x ∉ W) (b : y ∉ W) :
    ∃ v ∈ perp O.B W, O.B v x = 1 ∧ O.B v y ≠ 0 := by
  have one (z : V) (e : z ∉ W) : ∃ v ∈ perp O.B W, O.B v z = 1 := by
    obtain ⟨f,h,k⟩ := LinearMap.exists_extend_of_notMem (0 : W →ₗ[K] K) e 1
    obtain ⟨v,rfl⟩ := represents O.B f
    exact ⟨v,fun w m => DFunLike.congr_fun h ⟨w,m⟩,k⟩
  obtain ⟨v,h,p⟩ := one x a
  obtain ⟨w,k,q⟩ := one y b
  by_cases e : O.B v y = 0
  · by_cases l : O.B w x = 0
    · exact ⟨v+w,(perp O.B W).add_mem h k,by rw [O.B.add_left,p,l,add_zero],
        by rw [O.B.add_left,e,q,zero_add]; exact one_ne_zero⟩
    let c := O.s.σ (O.B w x)⁻¹
    have m : O.B.σ c = (O.B w x)⁻¹ := by rw [O.twist,O.s.invol]
    exact ⟨c • w,(perp O.B W).smul_mem _ k,by rw [O.B.scale_left,m,inv_mul_cancel₀ l],
      by rw [O.B.scale_left,m,q,mul_one]; exact inv_ne_zero l⟩
  exact ⟨v,h,p,e⟩

include hi in
theorem move_extension (d : finrank K W ≤ 2) (a : Extends O W x) (b : Extends O W y) :
    ∃ g : Derived O, (∀ w ∈ W, g.val w = w) ∧ g.val x = y := by
  by_cases e : O.B y x = 0
  · obtain ⟨v,k,u,r⟩ := common_partner O a.out b.out
    obtain ⟨c,s,p,q⟩ := O.adjust a.good.1 a.good.2 u
    have ex : Extends O W (v+c•x) :=
      ⟨fun m => one_ne_zero (s.symm.trans (O.B.flip_zero (a.orth _ m))),⟨p,q⟩,
        (perp O.B W).add_mem k ((perp O.B W).smul_mem _ a.orth)⟩
    have ne : O.B y (v+c•x) ≠ 0 := by
      rw [O.B.add,O.B.scale,e,mul_zero,add_zero]
      exact mt O.B.flip_zero r
    obtain ⟨g,h,l⟩ := move_across hi d a ex (s.trans_ne one_ne_zero)
    obtain ⟨f,t,i⟩ := move_across hi d ex b ne
    exact ⟨f*g,fun w m => (congrArg f.val (h _ m)).trans (t w m),(congrArg f.val l).trans i⟩
  exact move_across hi d a b e

end QIso.Supplement.Recognition
