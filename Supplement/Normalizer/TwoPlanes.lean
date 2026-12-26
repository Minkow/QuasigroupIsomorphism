import Supplement.Normalizer.Transport

/-!
# A common support for small isometries

Two orthogonal hyperbolic planes contain representatives of every
ordered pair of vectors. We use the second plane to enforce independence
without dividing by two or by a norm.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Isometry
open Module Submodule Polar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V] (O : Model K V) (hi : 35 < finrank K V)

include hi in
theorem first_vector (P : Pair O) {x : V} (n : x ≠ 0) :
    ∃ g : fullGroup O, g.val x ∈ plane K P.u P.v ∧ O.B (g.val x) P.u = 1 := by
  obtain ⟨c,b,q⟩ := correct_norm O P 0 (by simp) (by simp) x
  let y := (0 : V) + (P.v + c • P.u)
  have e : O.B y P.u = 1 := by
    unfold y
    rw [zero_add,O.B.add_left,P.vu,O.B.scale_left,P.uu,mul_zero,add_zero]
  have ny : y ≠ 0 := fun t => zero_ne_one ((O.B.zero_left _).symm.trans (t ▸ e))
  obtain ⟨g,_,gy⟩ := match_fixed O (by omega) (w := 0) (x := x) (y := y)
    (by rwa [span_zero_singleton,mem_bot]) (by rwa [span_zero_singleton,mem_bot]) b q (by simp)
  refine ⟨g,?_,gy.symm ▸ e⟩
  rw [gy,show y = c • P.u + (1 : K) • P.v by simp [y,add_comm]]
  exact in_plane c 1 P.u P.v

omit [Finite K] [Finite V] in
theorem second_vector (P Q : Pair O) (a : Q.u ∈ perp O.B (plane K P.u P.v))
    (b : Q.v ∈ perp O.B (plane K P.u P.v)) (w x : V)
    (m : w ∈ plane K P.u P.v) (k : O.B w P.u = 1) :
    ∃ y ∈ plane K P.u P.v ⊔ plane K Q.u Q.v,
      y ∉ (K ∙ w : Submodule K V) ∧ O.B y y = O.B x x ∧ O.q y = O.q x ∧ O.B y w = O.B x w := by
  let z := O.B w x • P.u
  have l : z ∈ plane K P.u P.v := Submodule.mem_sup_left
    (Submodule.smul_mem _ _ (mem_span_singleton_self _))
  obtain ⟨c,t,r⟩ := correct_norm O Q z (a z l) (b z l) x
  let y := z + (Q.v + c • Q.u)
  have u : Q.u ∈ plane K Q.u Q.v := Submodule.mem_sup_left (mem_span_singleton_self _)
  have v : Q.v ∈ plane K Q.u Q.v := Submodule.mem_sup_right (mem_span_singleton_self _)
  refine ⟨y,Submodule.mem_sup.mpr ⟨z,l,_,(plane K Q.u Q.v).add_mem v
    ((plane K Q.u Q.v).smul_mem c u),rfl⟩,?_,t,r,?_⟩
  · have e : O.B y Q.u = 1 := by
      unfold y
      rw [O.B.add_left,O.B.flip_zero (a z l),O.B.add_left,Q.vu,O.B.scale_left,
        Q.uu,mul_zero,add_zero,zero_add]
    intro h
    obtain ⟨d,t⟩ := mem_span_singleton.mp h
    rw [←t,O.B.scale_left,O.B.flip_zero (a w m),mul_zero] at e
    exact zero_ne_one e
  have e : O.B w y = O.B w x := by
    unfold y z
    rw [O.B.add,O.B.add,O.B.scale,O.B.flip_zero (b w m),O.B.scale,O.B.flip_zero (a w m),
      k,mul_zero,mul_one,zero_add,add_zero]
  rw [O.swap w y,e,←O.swap w x]

include hi in
theorem universal_support :
    ∃ U : Submodule K V, finrank K U ≤ 4 ∧ ∀ x y : V,
      ∃ g : fullGroup O, g.val x ∈ U ∧ g.val y ∈ U := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  obtain ⟨P⟩ := O.pair (by omega)
  let L := plane K P.u P.v
  have l : finrank K L ≤ 2 := plane_size K _ _
  obtain ⟨Q,a,b⟩ := spare O L (by omega)
  let U := L ⊔ plane K Q.u Q.v
  refine ⟨U,(finrank_add_le_finrank_add_finrank _ _).trans
    (Nat.add_le_add l (plane_size K Q.u Q.v)),fun x y => ?_⟩
  by_cases n : x = 0
  · subst x
    by_cases z : y = 0
    · subst y
      exact ⟨1,U.zero_mem,U.zero_mem⟩
    obtain ⟨g,t,_⟩ := first_vector O hi P z
    exact ⟨g,(map_zero g.val).symm ▸ U.zero_mem,Submodule.mem_sup_left t⟩
  obtain ⟨g,t,k⟩ := first_vector O hi P n
  have gx : g.val x ∈ U := Submodule.mem_sup_left t
  by_cases d : g.val y ∈ (K ∙ g.val x : Submodule K V)
  · obtain ⟨c,e⟩ := mem_span_singleton.mp d
    exact ⟨g,gx,e ▸ U.smul_mem c gx⟩
  obtain ⟨z,hz,nz,c,q,h⟩ := second_vector O P Q a b _ (g.val y) t k
  obtain ⟨r,fix,hit⟩ := match_fixed O (by omega) d nz c q h
  exact ⟨r*g,show r.val (g.val x) ∈ U from fix.symm ▸ gx,
    show r.val (g.val y) ∈ U from hit.symm ▸ hz⟩

end QIso.Supplement.Isometry
