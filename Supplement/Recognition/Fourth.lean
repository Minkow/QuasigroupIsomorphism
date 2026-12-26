import Supplement.Recognition.Chart

/-!
# Extending a singular triple in the derived group

Start with the fourth vector as one end of a hyperbolic pair.
The affine chart consists of targets attained by one rank-one
change. The original vector supplies one more target outside the chart.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V] (hi : 11 ≤ finrank K V) {O : Model K V}
  {U : Submodule K V} {x y : V}
include hi

theorem step_target (d : finrank K U ≤ 3) (a : Extends O U x)
    (b : Extends O U y) (e : O.B y x = 1) :
    ∃ g : Derived O, (∀ w ∈ U, g.val w = w) ∧ g.val x = y := by
  have neq : O.B y x ≠ O.B x x := by rw [e,a.good.1]; exact one_ne_zero
  obtain ⟨g,h,t,k,s⟩ := move O (b.good.1.trans a.good.1.symm)
    (b.good.2.trans a.good.2.symm) neq
  have z : x - y ≠ 0 := sub_ne_zero.mpr (fun p => neq (by rw [p]))
  have c : finrank K (U ⊔ K ∙ x : Submodule K V) ≤ 4 := (grow U x).trans (by omega)
  obtain ⟨u,r⟩ := cancel_line O hi ⟨g,h⟩ c z s
  exact ⟨u,fun w m => (r w (Submodule.mem_sup_left m)).trans
    (k w ((b.orth _ m).trans (a.orth _ m).symm)),
    (r x (Submodule.mem_sup_right (mem_span_singleton_self x))).trans t⟩

theorem fourth (d : finrank K U ≤ 3) (a : Extends O U x) :
    ∃ f : Option (Fin (Nat.card K ^ (finrank K V - 5))) → Derived O,
      (∀ i w, w ∈ U → (f i).val w = w) ∧ Function.Injective (fun i => (f i).val x) := by
  obtain ⟨l,b,e⟩ := LinearMap.exists_extend_of_notMem (0 : U →ₗ[K] K) a.out 1
  obtain ⟨y,_,s,q,k⟩ := realize O hi (U ⊔ K ∙ x)
    ((grow U x).trans (by omega)) 0 l
  have h : O.B y x = 1 := (k x (Submodule.mem_sup_right (mem_span_singleton_self x))).trans e
  let P : Pair O := ⟨x,y,a.good.1,s.trans (origin O).1,h,a.good.2,q.trans (origin O).2⟩
  have m : P.v ∈ perp O.B U := fun z hz =>
    (k _ (Submodule.mem_sup_left hz)).trans (DFunLike.congr_fun b ⟨_,hz⟩)
  obtain ⟨u,r⟩ := chart_family 3 d P a.orth m
  choose g fixed hit using fun i => step_target hi d a (r i).1 (r i).2
  have away (i) : (g i).val x ≠ x := by
    intro l
    have p : O.B (u i) x = 1 := (r i).2
    rw [← hit i,l,a.good.1] at p
    exact zero_ne_one p
  refine ⟨fun j => j.elim 1 g,?_,?_⟩
  · rintro (_|i) w hw
    · rfl
    exact fixed i w hw
  rintro (_|i) (_|j) t
  · rfl
  · exact (away j t.symm).elim
  · exact (away i t).elim
  change (g i).val x = (g j).val x at t
  rw [hit,hit] at t
  exact congrArg some (u.injective t)

end QIso.Supplement.Recognition
