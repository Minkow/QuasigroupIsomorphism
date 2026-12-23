import Supplement.FiniteDensity

/-!
# Restriction to a simple summand

We keep the action of the original group. Passage to the endomorphism
field does not replace the group by an abstractly isomorphic image.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module
universe u v
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  (ρ : G →* AddAut V) (S : Submodule (operatorRing ρ) V)

namespace Restrict

theorem stable (g : G) (x : S) : ρ g x.val ∈ S :=
  S.smul_mem (⟨(ρ g).toAddMonoidHom,Subring.subset_closure (Set.mem_range_self g)⟩ :
    operatorRing ρ) x.property

def rep : G →* AddAut S where
  toFun g := {
    toFun x := ⟨ρ g x.val,stable ρ S g x⟩
    invFun x := ⟨ρ g⁻¹ x.val,stable ρ S g⁻¹ x⟩
    left_inv x := Subtype.ext (show ρ g⁻¹ (ρ g x.val) = x.val by rw [map_inv]; simp)
    right_inv x := Subtype.ext (show ρ g (ρ g⁻¹ x.val) = x.val by rw [map_inv]; simp)
    map_add' x y := Subtype.ext (map_add (ρ g) x.val y.val) }
  map_one' := AddEquiv.ext fun x => Subtype.ext (show ρ 1 x.val = x.val by rw [map_one]; rfl)
  map_mul' a b := AddEquiv.ext fun x => Subtype.ext
    (show ρ (a*b) x.val = ρ a (ρ b x.val) by rw [map_mul]; rfl)

theorem restrict_ring (r : AddMonoid.End V) (m : r ∈ operatorRing ρ) :
    ∃ t : operatorRing (rep ρ S), ∀ x : S, (t.val x).val = r x.val := by
  induction m using Subring.closure_induction with
  | mem f h =>
    obtain ⟨g,rfl⟩ := h
    exact ⟨⟨(rep ρ S g).toAddMonoidHom,Subring.subset_closure
      (Set.mem_range_self g)⟩,fun _ => rfl⟩
  | zero => exact ⟨0,fun _ => rfl⟩
  | one => exact ⟨1,fun _ => rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    exact ⟨a+b,fun x => congrArg₂ (· + ·) (ha x) (hb x)⟩
  | neg f _ hf =>
    obtain ⟨a,ha⟩ := hf
    exact ⟨-a,fun x => congrArg Neg.neg (ha x)⟩
  | mul f g _ _ hf hg =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    exact ⟨a*b,fun x => (ha (b.val x)).trans (congrArg f (hb x))⟩

abbrev Coeff := End (operatorRing ρ) S

theorem scalar (g : G) (c : Coeff ρ S) (x : S) :
    rep ρ S g (c • x) = c • rep ρ S g x :=
  (map_smul c (⟨(ρ g).toAddMonoidHom,Subring.subset_closure
    (Set.mem_range_self g)⟩ : operatorRing ρ) x).symm

variable [Finite V] [IsSimpleModule (operatorRing ρ) S]

local instance coeffField : Field (Coeff ρ S) := schurField _ _

theorem dense : Dense (rep ρ S) (Coeff ρ S) := by
  intro f
  obtain ⟨r,hr⟩ := finite_density (operatorRing ρ) f.toAddMonoidHom (fun a x => map_smul f a x)
  obtain ⟨t,ht⟩ := restrict_ring ρ S r.val r.property
  have eq : f.toAddMonoidHom = t.val := AddMonoidHom.ext fun x =>
    (hr x).symm.trans (Subtype.ext (ht x).symm)
  rw [eq]
  exact t.property

end Restrict

end QIso.Supplement
