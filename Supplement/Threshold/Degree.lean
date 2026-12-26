import Supplement.Orders.Powers
import Supplement.Recognition.LinearCount
import Quasigroup.Omega

/-!
# The central quotient on the actual projective points

All nonzero scalars are charged, including those outside the image
of the center. This matters when comparing with the centralizer of
a simple restriction.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Moving
universe v
open Diagonal Factors
namespace Threshold
open Recognition Overlap
variable {G D V : Type v} [Group G] [Field D] [AddCommGroup V] [Module D V]
  {ρ : G →* AddAut V}
variable [Nontrivial V] (faith : Function.Injective ρ)
  (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x) (d : Dense ρ D)
include faith lin d

theorem action :
    ∃ π : (G ⧸ center G) →* Equiv.Perm (OrdinaryPoint D V), Function.Injective π := by
  let T : Subgroup (V ≃ₗ[D] V) := ⊤
  let f := (LinearModel.linear ρ lin).codRestrict T (fun _ => mem_top _)
  have a : Admits T (fun _ => True) := fun _ _ _ => trivial
  let s := a.action.comp f
  have h : s.ker = center G := by
    apply le_antisymm
    · intro g t
      suffices m : ∃ c : D, ∀ x, ρ g x = c • x by
        obtain ⟨_,b⟩ := m
        exact Orders.central faith lin b
      apply scalar_of_lines D (ρ g).toAddMonoidHom (lin g)
      intro x
      by_cases n : x = 0
      · exact ⟨0,by rw [n,map_zero,zero_smul]⟩
      let X : OrdinaryPoint D V := Point.ofVec D n trivial
      have e : a.send (f g) X = X := DFunLike.congr_fun (MonoidHom.mem_ker.mp t) X
      have u := a.carries (f g) X (show x ∈ X.line from Submodule.mem_span_singleton_self _)
      rw [e] at u
      obtain ⟨c,r⟩ := Submodule.mem_span_singleton.mp
        (show ρ g x ∈ (D ∙ x : Submodule D V) from u)
      exact ⟨c,r.symm⟩
    intro g t
    obtain ⟨c,e⟩ := PolarModel.central_scalar d t
    apply MonoidHom.mem_ker.mpr
    apply Equiv.Perm.ext
    intro X
    apply (a.send (f g) X).same X ((f g).val.map_ne_zero_iff.mpr X.nz) (a.image _ _)
    change ρ g X.vec ∈ X.line
    rw [e]
    exact X.line.smul_mem c X.mem
  let e := QuotientGroup.quotientMulEquivOfEq h.symm
  exact ⟨(QuotientGroup.kerLift s).comp e.toMonoidHom,
    (QuotientGroup.kerLift_injective s).comp e.injective⟩

theorem degree [Finite V] [Nontrivial (G ⧸ center G)] :
    leastIndex (G ⧸ center G) * Nat.card Dˣ ≤ Nat.card V := by
  obtain ⟨π,k⟩ := action faith lin d
  letI := Fintype.ofFinite (OrdinaryPoint D V)
  have h := leastIndex_action π k
  rw [←Nat.card_eq_fintype_card] at h
  rw [Nat.card_units]
  exact (Nat.mul_le_mul_right _ h).trans ((Nat.le_add_right _ 1).trans_eq (ordinary_card D V))

end Threshold
end QIso.Supplement
