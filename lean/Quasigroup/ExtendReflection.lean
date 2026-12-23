import Quasigroup.PartTransport

/-! Rank-one maps on the complement extend by exactly the same
formula, with the vector regarded as an ambient vector. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sesqui
open Module
universe u v w l
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {W : Type w} [AddCommGroup W] [Module K W]

variable {U : Type l} [AddCommGroup U] [Module K U]
    {B : Form K V} {C : Form K W} {H : U → U → K}

namespace Part
variable (D : Part B H)

def embed : (D.rest ≃ₗ[K] D.rest) →* (V ≃ₗ[K] V) where
  toFun := D.adjoin D
  map_one' := by
    apply LinearEquiv.ext
    intro x
    obtain ⟨⟨a,u⟩,rfl⟩ := D.split.surjective x
    rw [D.apply_split]
    rfl
  map_mul' g h := by
    apply LinearEquiv.ext
    intro x
    obtain ⟨⟨a,u⟩,rfl⟩ := D.split.surjective x
    change D.adjoin D _ _ = D.adjoin D g (D.adjoin D h _)
    rw [D.apply_split,D.apply_split,D.apply_split]
    rfl

theorem extends_one {g : D.rest ≃ₗ[K] D.rest} (h : g ∈ D.reduced.elementary) :
    D.embed g ∈ B.elementary := by
  obtain ⟨z,s,ok,t⟩ := h
  refine ⟨z.val,s,ok,?_⟩
  intro v
  obtain ⟨⟨a,u⟩,rfl⟩ := D.split.surjective v
  change D.adjoin D g _ = _
  rw [D.apply_split,D.apply,D.apply,t]
  change D.put a + (u.val - (B z.val u.val / s) • z.val) =
    D.put a + u.val - (B z.val (D.put a + u.val) / s) • z.val
  rw [B.add,B.flip_zero ((D.orth _).mp z.property a),zero_add,add_sub_assoc]

theorem extend_generated :
    D.reduced.generated ≤ B.generated.comap D.embed := by
  apply (Subgroup.closure_le _).mpr
  intro g h
  exact Subgroup.subset_closure (D.extends_one h)

theorem stabilizer (generated : D.reduced.generated = D.reduced.iso)
    {f : V ≃ₗ[K] V} (hf : f ∈ B.iso) (fix : D.aligns D f) : f ∈ B.generated := by
  have h : D.restrict D f hf fix ∈ D.reduced.generated := by
    rw [generated]
    exact D.restrict_iso D f hf fix
  have t := D.extend_generated h
  change D.adjoin D _ ∈ B.generated at t
  rwa [D.back_again] at t

theorem generate (generated : D.reduced.generated = D.reduced.iso)
    (transitive : ∀ f ∈ B.iso, ∃ g ∈ B.generated, ∀ a, g (D.put a) = f (D.put a)) :
    B.generated = B.iso := by
  apply le_antisymm B.contained
  intro f hf
  obtain ⟨g,hg,k⟩ := transitive f hf
  have fix : D.aligns D (g⁻¹*f) := by
    intro a
    change g.symm (f (D.put a)) = _
    rw [← k,LinearEquiv.symm_apply_apply]
  have h := D.stabilizer generated (B.iso.mul_mem (B.iso.inv_mem (B.contained hg)) hf) fix
  simpa only [mul_inv_cancel_left] using B.generated.mul_mem hg h

end Part
end QIso.Sesqui
