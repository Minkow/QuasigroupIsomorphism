import Quasigroup.CommutingSections

/-! Passing from the separate factors to the product needs only
commutation and the vanishing theorem on all subquotients of the
restriction to each factor. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest
open Gluing Gluing.Patch Tensor
universe u v w d
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {W : Type w} [AddCommGroup W] [DistribMulAction G W]

universe i t
variable {I : Type i} [DecidableEq I] {H : I → Type t} [∀ j, Group (H j)]

namespace AllSections

variable (σ : ∀ j, H j →* G)

def prior (s : Finset I) (W : Type w) [AddCommGroup W] [DistribMulAction G W] : AddSubgroup W where
  carrier := {w | ∀ j ∈ s, ∀ g, σ j g • w = w}
  zero_mem' _ _ _ := smul_zero _
  add_mem' h k _ hj g := by rw [smul_add,h _ hj,k _ hj]
  neg_mem' h _ hj g := by rw [smul_neg,h _ hj]

variable (comm : Pairwise fun i j => ∀ a b, Commute (σ i a) (σ j b))
include comm

omit [DecidableEq I] in
theorem simultaneous [Module (ZMod p) W] [Finite W] (R : Section G V W) (P : Patch G W)
    (good : ∀ j, Along.{u,v,w,t} p (σ j) V) (s : Finset I) :
    ∃ z : W, ∀ j ∈ s, ∀ g, P.error (σ j g) = σ j g • z - z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert j s fresh ih =>
    obtain ⟨z,e⟩ := ih
    let Q := P.changeOrigin z
    have stable : ∀ b, ∀ x ∈ prior σ s W, σ j b • x ∈ prior σ s W := by
      intro b x hx i hi a
      have ne : i ≠ j := by rintro rfl; exact fresh hi
      rw [←mul_smul,(comm ne a b).eq,mul_smul,hx i hi]
    have inside : ∀ b, Q.error (σ j b) ∈ prior σ s W := by
      intro b i hi a
      have ne : i ≠ j := by rintro rfl; exact fresh hi
      exact Q.commute_fixed ((P.changed_zero z _).mpr (e i hi a)) (comm ne a b)
    obtain ⟨w,hw,k⟩ := on_subspace (p := p) (σ j) R (good j) Q _ stable inside
    refine ⟨w+z,?_⟩
    intro i hi a
    rw [smul_add]
    rcases Finset.mem_insert.mp hi with rfl|hi
    · have t := k a
      unfold Q at t
      rw [changed,sub_eq_iff_eq_add] at t
      rw [t]
      abel
    rw [e _ hi,hw i hi]
    abel

omit comm in
theorem product [Finite I] [DistribMulAction (∀ j, H j) V]
    (h : ∀ j, Along.{max i t,v,d,t} p (MonoidHom.mulSingle H j) V) :
    AllSections.{max i t,v,d} p (∀ j, H j) V := by
  letI := Fintype.ofFinite I
  intro M _ _ _ _ R P
  obtain ⟨z,e⟩ := simultaneous (MonoidHom.mulSingle H) (fun _ _ ne => Pi.mulSingle_commute ne)
    (p := p) R P h Finset.univ
  refine ⟨z,fun g => (P.changed_zero _ _).mp ?_⟩
  exact Subgroup.pi_mem_of_mulSingle_mem _ (fun j => (P.changed_zero _ _).mpr (e j (Finset.mem_univ _) _))

end AllSections
end QIso.BlockTest
