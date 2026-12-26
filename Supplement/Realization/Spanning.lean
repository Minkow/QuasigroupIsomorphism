import Supplement.Realization.Coordinates
import Supplement.ProjectiveGenerators

/-!
# Extending equalities from the chosen directions

Every vector is a difference of two sums of admissible vectors.
A rule that is additive and zero on the cone therefore vanishes.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Realization
open Module Submodule Polar Isometry Recognition
universe u v
variable {K V W : Type v} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def Spanning (S : Cone K V) :=
  ∀ v : V, ∃ x y z, S.P x ∧ S.P y ∧ S.P z ∧ v = x - (y+z)

theorem ordinary_spans (K V : Type v) [Field K] [AddCommGroup V] [Module K V]
    [Finite V] (hi : 35 < finrank K V) : Spanning (ordinary K V hi) :=
  fun v => ⟨v,0,0,trivial,trivial,trivial,by simp⟩

theorem polar_spans [Finite K] [Finite V] (O : Model K V) (hi : 35 < finrank K V) :
    Spanning (polar O hi) := by
  intro v
  obtain ⟨P,l,k⟩ := spare O (K ∙ v) (by have := size_line K v; omega)
  obtain ⟨a,b,t⟩ := correct_norm O P v (l _ (mem_span_singleton_self _))
    (k _ (mem_span_singleton_self _)) 0
  have s : Singular O P.u := ⟨P.uu,P.qu⟩
  exact ⟨v+(P.v+a•P.u),P.v,a•P.u,⟨b.trans (origin O).1,t.trans (origin O).2⟩,
    ⟨P.vv,P.qv⟩,s.scale a,(add_sub_cancel_right _ _).symm⟩

variable {S : Cone K V} {T : Cone K W} {f : JoinMap S T}

omit [Module K W] in
theorem Spanning.eq (s : Spanning S) {F H : V →+ W}
    (t : ∀ x, Vertex S x → F x = H x) (v : V) : F v = H v := by
  have k (x : V) (m : S.P x) : F x = H x := by
    by_cases n : x = 0
    · rw [n,map_zero,map_zero]
    exact t x ⟨m,n⟩
  obtain ⟨x,y,z,a,b,c,d⟩ := s v
  rw [d,map_sub,map_sub,map_add,map_add,k x a,k y b,k z c]

theorem Implements.proportional [Finite V] {C : Coordinates K V K W}
    (h : Implements f C) (s : Spanning S) (g : W ≃ₗ[K] W)
    (pt : ∀ x, Vertex S x → ∃ c : K, g (C.e x) = c • C.e x) :
    g ∈ Subgroup.center (W ≃ₗ[K] W) := by
  let H := g.toLinearMap.toAddMonoidHom.comp C.e.toAddMonoidHom
  obtain ⟨c,t⟩ := uniform S C.e H (fun _ m => (h _ m).na)
    (fun _ _ e => (h _ e.fst).apart (h _ e.snd) e.apart) (fun _ _ _ => map_add _ _ _)
    (fun _ _ _ => map_add _ _ _) pt
  have a (y : W) : g y = c • y := by
    obtain ⟨x,rfl⟩ := C.e.surjective y
    exact s.eq (F := H) (H := c • C.e.toAddMonoidHom) t x
  apply Subgroup.mem_center_iff.mpr
  intro k
  apply LinearEquiv.ext
  intro y
  change k (g y) = g (k y)
  rw [a,a,map_smul]

theorem Implements.induces [Finite V] {C : Coordinates K V K W} (h : Implements f C)
    (s : Spanning S) {D : Subgroup (W ≃ₗ[K] W)} (ρ : D →* (V ≃ₗ[K] V))
    (β : MulAut (D ⧸ Subgroup.center D))
    (m : ∀ a b : D, β (QuotientGroup.mk a) = QuotientGroup.mk b →
      ∀ x y, Lift f x y → Lift f (ρ a x) (b.val y)) : Induces ρ C β := by
  intro a b t
  symm
  apply QuotientGroup.eq.mpr
  apply h.proportional s
  intro x v
  have r := m a b t x _ (h x v)
  obtain ⟨c,_,e⟩ := (h _ r.source).same r
  refine ⟨c,?_⟩
  change b.val.symm (C.move (ρ a) (C.e x)) = _
  rw [C.move_apply,e,map_smul,b.val.symm_apply_apply]

theorem Lift.transport {G : Type u} [Group G] {A : Subgroup (V ≃ₗ[K] V)}
    {D : Subgroup (W ≃ₗ[K] W)} {C : Cover A G} {E : Cover D G}
    {h : Admits A S.P} {k : Admits D T.P} {x : V} {y : W} (l : Lift f x y)
    (m : Matches (C.act h) (E.act k) f.e) (a : A) (b : D) (r : C.π a = E.π b) :
    Lift f (a.val x) (b.val y) := by
  obtain ⟨X,n,u⟩ := l.data
  refine ⟨a.val.map_ne_zero_iff.mpr l.nx,b.val.map_ne_zero_iff.mpr l.na,
    _,C.act_mem h a n,?_⟩
  rw [m,r]
  exact E.act_mem k b u

end QIso.Supplement.Realization
