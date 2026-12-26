import Supplement.Realization.Pairing

/-!
# Extending from the singular cone by duality

For an arbitrary vector prescribe its pairings with all lifted
singular directions. These equations are consistent by a decomposition
into three singular vectors. They determine a unique vector since
singular directions separate the ambient space.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Realization
open Module Submodule Polar Isometry Recognition
universe u v
variable {K V W : Type v} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
  [Finite V] [Finite K] {O : Model K V} {hi : 11 ≤ finrank K V}
  {f : JoinMap (polar O hi) (polar O hi)} {x y z : V}

theorem separates_vectors (hi : 11 ≤ finrank K V)
    (t : ∀ x, Vertex (polar O hi) x → O.B x z = 0) : z = 0 := by
  by_contra n
  obtain ⟨r,_,e⟩ := functional (K := K) (U := ⊥) (x := z) (by rwa [mem_bot])
  obtain ⟨v,k,a,b,h⟩ := realize O hi (K ∙ z) ((size_line K _).trans (by decide)) 0 r
  have u : Vertex (polar O hi) v :=
    ⟨⟨a.trans (origin O).1,b.trans (origin O).2⟩,fun q => k (by rw [q]; exact Submodule.zero_mem _)⟩
  exact one_ne_zero (((h _ (mem_span_singleton_self _)).trans e).symm.trans (t v u))

variable (l : Lifted f)

theorem lifted_separates (t : ∀ x, Vertex (polar O hi) x → O.B (l.F x) z = 0) : z = 0 := by
  apply separates_vectors (O := O) hi
  intro y v
  let Y : Lines (polar O hi) := Point.ofVec K v.nz v.good
  obtain ⟨X,e⟩ := f.e.surjective Y
  have u : Vertex (polar O hi) X.vec := ⟨X.good,X.nz⟩
  have a := l.lifts u
  have m := a.along X.mem
  rw [e] at m
  have d : y ∈ Y.line := Point.ofVec_mem K v.nz v.good
  obtain ⟨c,_,p⟩ := Y.transfer Y v.nz a.na d m rfl
  rw [p,O.B.scale_left,t _ u,mul_zero]

variable (τ : K ≃+* K) (c : V → K)

def Values (v w : V) := ∀ x, Vertex (polar O hi) x → O.B (l.F x) w = c x * τ (O.B x v)

theorem Values.unique {l : Lifted f} {τ : K ≃+* K} {c : V → K}
    (s : Values l τ c x y) (t : Values l τ c x z) : y = z := by
  apply sub_eq_zero.mp
  apply lifted_separates l
  intro r h
  rw [O.B.sub_right,s r h,t r h,sub_self]

theorem Values.add {l : Lifted f} {τ : K ≃+* K} {c : V → K} {v w : V}
    (s : Values l τ c x y) (t : Values l τ c v w) : Values l τ c (x+v) (y+w) := by
  intro r h
  rw [O.B.add,O.B.add,s r h,t r h,map_add,mul_add]

theorem Values.sub {l : Lifted f} {τ : K ≃+* K} {c : V → K} {v w : V}
    (s : Values l τ c x y) (t : Values l τ c v w) : Values l τ c (x-v) (y-w) := by
  intro r h
  rw [O.B.sub_right,O.B.sub_right,s r h,t r h,map_sub,mul_sub]

theorem Values.scale {l : Lifted f} {τ : K ≃+* K} {c : V → K}
    (s : Values l τ c x y) (a : K) : Values l τ c (a • x) (τ a • y) := by
  intro r h
  rw [O.B.scale,O.B.scale,s r h,map_mul,mul_left_comm]

theorem extend_lift (n : ∀ x, Vertex (polar O hi) x → c x ≠ 0)
    (good : ∀ v, Singular O v → Values l τ c v (l.F v)) : ∃ C, Implements f C := by
  have all (v : V) : ∃ w, Values l τ c v w := by
    obtain ⟨r,s,t,a,b,k,rfl⟩ := polar_spans O hi v
    exact ⟨_,(good r a).sub ((good s b).add (good t k))⟩
  choose F v using all
  have inj (y : V) (e : F y = 0) : y = 0 := by
    apply separates_vectors (O := O) hi
    intro r h
    have t := v y r h
    rw [e,O.B.zero_right] at t
    exact τ.injective (((mul_eq_zero.mp t.symm).resolve_left (n r h)).trans (map_zero _).symm)
  obtain ⟨C,r⟩ := semilinear_coordinates τ F (fun a b => (v _).unique ((v a).add (v b)))
    (fun a b => (v _).unique ((v b).scale a)) inj rfl
  refine ⟨C,fun x h => ?_⟩
  rw [r,(v x).unique (good _ h.good)]
  exact l.lifts h

theorem polar_coordinates (h : Collineation (O := O) (D := O) f.e) :
    ∃ C, Implements f C := by
  obtain ⟨l⟩ := f.normalize
  obtain ⟨τ,t⟩ := l.field
  have rule (x : V) : ∃ a : K, Vertex (polar O hi) x →
      a ≠ 0 ∧ ∀ y, Singular O y → O.B (l.F x) (l.F y) = a * τ (O.B x y) := by
    by_cases b : Vertex (polar O hi) x
    · obtain ⟨a,n,e⟩ := pairing_rule l h τ t b
      exact ⟨a,fun _ => ⟨n,e⟩⟩
    exact ⟨0,fun k => (b k).elim⟩
  choose c a using rule
  exact extend_lift l τ c (fun _ v => (a _ v).1) (fun _ u _ v => (a _ v).2 _ u)

end QIso.Supplement.Realization
