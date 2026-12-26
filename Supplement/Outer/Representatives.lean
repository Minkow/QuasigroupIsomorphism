import Supplement.Outer.Duality

/-!
# Matrix representatives with their prescribed quotient action
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Outer
open Module Subgroup
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {T H : Subgroup (V ≃ₗ[K] V)} {a b : MulAut (T ⧸ center T)}
  {f g : V ≃+ V}

def Implements (a : MulAut (T ⧸ center T)) (f : V ≃+ V) : Prop :=
  ∀ u : T, ∃ w : T, a (QuotientGroup.mk u) = QuotientGroup.mk w ∧
    ∀ x, f (u.val x) = w.val (f x)

theorem Implements.mul (s : Implements a f) (t : Implements b g) :
    Implements (a*b) (g.trans f) := by
  intro u
  obtain ⟨r,h,k⟩ := t u
  obtain ⟨w,i,j⟩ := s r
  exact ⟨w,by rw [MulAut.mul_apply,h,i],fun x => by rw [AddEquiv.trans_apply,k,j]; rfl⟩

theorem Implements.inv [Finite T] (s : Implements a f) : Implements a⁻¹ f.symm := by
  choose l eq action using s
  have inj : Function.Injective l := by
    intro u w e
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    apply f.injective
    rw [action,action,e]
  intro t
  obtain ⟨u,rfl⟩ := Finite.surjective_of_injective inj t
  refine ⟨u,by rw [←eq,MulAut.inv_apply_self],fun x => ?_⟩
  apply f.injective
  rw [f.apply_symm_apply,action,f.apply_symm_apply]

def By (T H : Subgroup (V ≃ₗ[K] V)) (a : MulAut (T ⧸ center T)) : Prop :=
  ∃ f ∈ H, Implements a f.toAddEquiv

theorem by_closed (T H : Subgroup (V ≃ₗ[K] V)) : Closed (By T H) where
  one := ⟨1,H.one_mem,fun u => ⟨u,rfl,fun _ => rfl⟩⟩
  mul := by
    rintro a b ⟨f,h,s⟩ ⟨g,k,t⟩
    exact ⟨f*g,H.mul_mem h k,s.mul t⟩

theorem matrices_commute [Finite T] {f g : V ≃ₗ[K] V}
    (s : Implements a f.toAddEquiv) (t : Implements b g.toAddEquiv) :
    Implements ⁅a,b⁆ (⁅f,g⁆ : V ≃ₗ[K] V).toAddEquiv := by
  rw [ratio,ratio]
  exact (s.mul t).mul (t.mul s).inv

theorem By.inner (c : By T T a) : a ∈ Factors.inners (T ⧸ center T) := by
  obtain ⟨f,h,act⟩ := c
  let t : T := ⟨f,h⟩
  let π := QuotientGroup.mk' (center T)
  refine ⟨π t,?_⟩
  apply MulEquiv.ext
  intro x
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (center T) x
  obtain ⟨w,l,e⟩ := act u
  have eq : t*u = w*t := by
    apply Subtype.ext
    apply LinearEquiv.ext
    exact e
  change MulAut.conj (π t) (π u) = a (QuotientGroup.mk u)
  rw [MulAut.conj_apply,l,←map_mul,eq,map_mul,mul_inv_cancel_right]
  rfl

theorem below_inner [Finite T] (n : ℕ)
    (m : ∀ a ∈ derivedSeries (MulAut (T ⧸ center T)) n, By T H a) (l : ⁅H,H⁆ ≤ T) :
    derivedSeries (Factors.Out (T ⧸ center T)) (n+1) = ⊥ := by
  apply derived_outer
  apply commutator_le.mpr
  intro a ha b hb
  obtain ⟨f,h,s⟩ := m a ha
  obtain ⟨g,k,t⟩ := m b hb
  exact By.inner ⟨_,l (commutator_mem_commutator h k),matrices_commute s t⟩

end QIso.Supplement.Outer
