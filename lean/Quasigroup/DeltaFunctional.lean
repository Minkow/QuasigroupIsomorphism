import Quasigroup.FixedFunctional

/-! First differences on an arbitrary set E span a G-module, even
if G does not preserve E. A functional invariant on that module
turns every difference of a vector in E into an additive character. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Moving
open Gluing Module
universe u v w i
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
  {V : Type v} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

variable (G) (E : Set V)

def differences (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] :=
  Submodule.span (ZMod p) {z | ∃ (g : G) (x : V), x ∈ E ∧ g • x - x = z}

theorem difference_mem {x : V} (hx : x ∈ E) (g : G) :
    g • x - x ∈ differences G E p := Submodule.subset_span ⟨g,x,hx,rfl⟩

theorem difference_stable :
    InvariantUnder G (differences G E p).toAddSubgroup := by
  intro g x hx
  change g • x ∈ differences G E p
  let f := (DistribMulAction.toAddMonoidHom V g).toZModLinearMap p
  suffices differences G E p ≤ (differences G E p).comap f from this hx
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨h,y,k,rfl⟩
  change g • (h • y-y) ∈ differences G E p
  rw [smul_sub,← mul_smul,← sub_sub_sub_cancel_right _ _ y]
  exact (differences G E p).sub_mem (difference_mem G E k _) (difference_mem G E k _)

def Homogeneous {G : Type u} [Group G] (f : G → ZMod p) := ∀ x y, f (x*y) = f x + f y

theorem character [Finite V] (hp : IsPGroup p G) (moved : ∃ (g : G) (x : V), x ∈ E ∧ g • x ≠ x) :
    ∃ f : V →ₗ[ZMod p] ZMod p,
      (∀ x ∈ E, Homogeneous (fun g : G => f (g • x-x))) ∧
      ∃ (g : G) (x : V), x ∈ E ∧ f (g • x-x) ≠ 0 := by
  have h : differences G E p ≠ ⊥ := by
    obtain ⟨g,x,k,t⟩ := moved
    exact (Submodule.ne_bot_iff _).mpr ⟨_,difference_mem G E k g,sub_ne_zero.mpr t⟩
  obtain ⟨f,fix,ne⟩ := functional (difference_stable G E) hp h
  refine ⟨f,?_,?_⟩
  · intro x hx a b
    have e : (a*b) • x-x = (a • x-x) + a • (b • x-x) := by
      rw [mul_smul,smul_sub]
      abel
    dsimp only
    rw [e,map_add,fix _ _ (difference_mem G E hx b)]
  by_contra! null
  exact ne (Submodule.span_le.mpr (by
    rintro _ ⟨g,x,k,rfl⟩
    exact LinearMap.mem_ker.mpr (null g x k)))

end QIso.Moving
