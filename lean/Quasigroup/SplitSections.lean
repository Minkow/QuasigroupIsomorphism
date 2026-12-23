import Quasigroup.ChangeSection

/-! Pass vanishing to every subquotient if all invariant
additive subgroups admit equivariant retractions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest
open Gluing Gluing.Patch Tensor
universe u v w d
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {W : Type w} [AddCommGroup W] [DistribMulAction G W]

def SplitAll (G V : Type*) [Group G] [AddCommGroup V] [DistribMulAction G V] :=
  ∀ D : AddSubgroup V, InvariantUnder G D → ∃ r : V →+ V,
    (∀ v, r v ∈ D) ∧ (∀ v ∈ D, r v = v) ∧ ∀ (g : G) v, r (g • v) = g • r v

def intertwining (G : Type u) [Group G] [DistribMulAction G V] [DistribMulAction G W]
    (f : V →+ W) : Subgroup G where
  carrier := {g | ∀ x, f (g • x) = g • f x}
  one_mem' := fun x => by rw [one_smul,one_smul]
  mul_mem' := by
    intro a b ha hb x
    rw [mul_smul,mul_smul,ha,hb]
  inv_mem' := by
    intro a ha x
    rw [eq_inv_smul_iff,←ha,smul_inv_smul]

theorem SplitAll.lift (h : SplitAll G V) (R : Section G V W) :
    ∃ f : W →+ V, (∀ w, R.rel (f w) w) ∧ ∀ (g : G) w, f (g • w) = g • f w := by
  obtain ⟨r,into,same,act⟩ := h _ R.kernel_stable
  have unique {x y : V} {w : W} (a : R.rel x w) (b : R.rel y w)
      (s : r x = 0) (t : r y = 0) : x = y := by
    have e := same _ ((R.congruent a b).mpr rfl)
    rw [map_sub,s,t,sub_zero] at e
    exact sub_eq_zero.mp e.symm
  have normalized (w : W) : ∃ x, R.rel x w ∧ r x = 0 := by
    obtain ⟨x,hx⟩ := R.onto w
    exact ⟨x-r x,by simpa only [sub_zero] using R.sub hx (show R.rel (r x) 0 from into x),
      by rw [map_sub,same _ (into x),sub_self]⟩
  choose f rel zero using normalized
  have add (x y : W) : f (x+y) = f x + f y :=
    unique (rel _) (R.add (rel x) (rel y)) (zero _) (by rw [map_add,zero,zero,add_zero])
  refine ⟨AddMonoidHom.mk' f add,rel,?_⟩
  intro g w
  change f (g • w) = g • f w
  exact unique (rel _) (R.equiv g (rel w)) (zero _) (by rw [act,zero,smul_zero])

theorem SplitAll.descend (h : SplitAll G V) (whole : HOneZero G V)
    (R : Section G V W) : HOneZero G W := by
  intro P
  obtain ⟨f,rel,eqv⟩ := h.lift R
  obtain ⟨z,hz⟩ := whole (P.compose f eqv)
  obtain ⟨r,into,same,act⟩ := h _ R.domain_stable
  obtain ⟨w,hw⟩ := (show ∃ w, R.rel (r z) w from into z)
  refine ⟨w,fun g => ?_⟩
  have e := congrArg r (hz g)
  rw [compose_error,same _ (show f (P.error g) ∈ R.domain from ⟨_,rel _⟩),map_sub,act] at e
  apply R.unique (rel _)
  rw [e]
  exact R.sub (R.equiv g hw) hw

omit [Fact p.Prime] in
theorem SplitAll.sections (h : SplitAll G V) (whole : HOneZero G V) :
    AllSections p G V := fun R => h.descend whole R

end QIso.BlockTest
