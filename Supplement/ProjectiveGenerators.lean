import Supplement.AutomorphismClosure
import Supplement.PerfectImages

/-!
# Recovering matrix representatives of projective generators

A generator is specified only by an equality in the ambient projective
linear group. Perfection of the source makes the conjugated matrices
belong to the target group. This provides actual lifts, one element at
a time, before the composition argument.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Separation
universe v
variable {K U V : Type v} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]

def Coordinates.matrices (C : Coordinates K U K V) : (U ≃ₗ[K] U) →* (V ≃ₗ[K] V) where
  toFun := C.move
  map_one' := by
    apply LinearEquiv.ext
    intro y
    obtain ⟨x,rfl⟩ := C.e.surjective y
    exact C.move_apply _ x
  map_mul' f g := by
    apply LinearEquiv.ext
    intro y
    obtain ⟨x,rfl⟩ := C.e.surjective y
    change C.move (f*g) (C.e x) = C.move f (C.move g (C.e x))
    rw [C.move_apply,C.move_apply,C.move_apply]
    rfl

section
variable {G M : Type v} [Group G] [Group M] {D : Subgroup M}

/-- A perfect subgroup contained in a central enlargement already lies
in the original group. No perfection hypothesis is needed on the target. -/
theorem perfect_inside (f : G →* M) (p : Perfect (⊤ : Subgroup G))
    (hit : ∀ a, ∃ b ∈ D, (QuotientGroup.mk (f a) : M ⧸ center M) = QuotientGroup.mk b) :
    f.range ≤ D := by
  have k : Extension.Central (QuotientGroup.mk' (center M)).ker := by
    rw [Extension.central_iff,QuotientGroup.ker_mk']
  have e : ⁅f.range,f.range⁆ = f.range := perfect_range f p
  rw [←e]
  apply commutator_le.mpr
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  obtain ⟨a,ha,ax⟩ := hit x
  obtain ⟨b,hb,by'⟩ := hit y
  rw [Extension.same_left k ax,Extension.same_right k by']
  rw [commutatorElement_def]
  exact D.mul_mem (D.mul_mem (D.mul_mem ha hb) (D.inv_mem ha)) (D.inv_mem hb)

theorem restrict_projective (a b : D)
    (h : (QuotientGroup.mk a.val : M ⧸ center M) = QuotientGroup.mk b.val) :
    (QuotientGroup.mk a : D ⧸ center D) = QuotientGroup.mk b := by
  apply QuotientGroup.eq.mpr
  apply mem_center_iff.mpr
  intro g
  exact Subtype.ext (mem_center_iff.mp (QuotientGroup.eq.mp h) g.val)

end

variable {T : Subgroup (V ≃ₗ[K] V)}

/-- The displayed matrices need agree only modulo the center of GL. -/
def Induces (ρ : T →* (U ≃ₗ[K] U)) (C : Coordinates K U K V)
    (β : MulAut (T ⧸ center T)) : Prop :=
  ∀ a b : T, β (QuotientGroup.mk a) = QuotientGroup.mk b →
    (QuotientGroup.mk (C.move (ρ a)) : (V ≃ₗ[K] V) ⧸ center (V ≃ₗ[K] V)) =
      QuotientGroup.mk b.val

theorem Induces.lift {ρ : T →* (U ≃ₗ[K] U)} {C : Coordinates K U K V}
    {β : MulAut (T ⧸ center T)} (h : Induces ρ C β) (p : Perfect (⊤ : Subgroup T)) :
    Carries ρ T.subtype β := by
  have out (a : T) : ∃ b : T, β (QuotientGroup.mk a) = QuotientGroup.mk b := by
    obtain ⟨b,t⟩ := QuotientGroup.mk'_surjective (center T) (β (QuotientGroup.mk a))
    exact ⟨b,t.symm⟩
  have sub : (C.matrices.comp ρ).range ≤ T := by
    apply perfect_inside _ p
    intro a
    obtain ⟨b,ab⟩ := out a
    exact ⟨b.val,b.property,h a b ab⟩
  refine ⟨C,fun a => ?_⟩
  obtain ⟨b,ab⟩ := out a
  let k : T := ⟨C.move (ρ a),sub ⟨a,rfl⟩⟩
  exact ⟨k,ab.trans (restrict_projective k b (h a b ab)).symm,fun x => (C.move_apply _ x).symm⟩

end QIso.Supplement
