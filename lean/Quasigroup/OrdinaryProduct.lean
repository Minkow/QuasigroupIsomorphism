import Quasigroup.OrdinaryActive
import Quasigroup.CommutingSections

/-! A single factor with zero H⁰ and H¹ controls all cocycles for a
direct product. There is no condition on the other actions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Ordinary
open Gluing Gluing.Patch BlockTest Tensor Separation
attribute [local instance] contra Tensor.diagonal
universe u v w t r i
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
    {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]

variable {I : Type i} [DecidableEq I] [Finite I]
    {F : I → Type t} [∀ j, Group (F j)] {j k : I}
    {M : Type v} [AddCommGroup M] [DistribMulAction (∀ a, F a) M]
    {N : Type w} [AddCommGroup N] [DistribMulAction (∀ a, F a) N]

abbrev inject (F : I → Type t) [∀ j, Group (F j)] (j : I) :=
  MonoidHom.mulSingle F j

def At (F : I → Type t) [∀ j, Group (F j)] (j : I)
    (M : Type v) [AddCommGroup M] [DistribMulAction (∀ a, F a) M] :=
  letI := DistribMulAction.compHom M (inject F j)
  Active (F j) M

def Local (F : I → Type t) [∀ j, Group (F j)] (j : I)
    (M : Type v) [AddCommGroup M] [DistribMulAction (∀ a, F a) M] :=
  letI := DistribMulAction.compHom M (inject F j)
  HOneZero (F j) M

def Fixed (F : I → Type t) [∀ j, Group (F j)] (j : I)
    (M : Type v) [AddCommGroup M] [DistribMulAction (∀ a, F a) M] :=
  ∀ g : F j, ∀ x : M, inject F j g • x = x

omit [Finite I] in
theorem local_origin (h : Local F j M) (P : Patch (∀ a, F a) M) :
    ∃ z : M, ∀ x : F j, inject F j x ∈ (P.changeOrigin z).homogeneous := by
  letI := DistribMulAction.compHom M (inject F j)
  obtain ⟨z,t⟩ := h (AllSections.onMap (inject F j) P)
  exact ⟨z,fun x => (P.changed_zero z _).mpr
    ((AllSections.onMap_error (inject F j) P x).symm.trans (t x))⟩

theorem At.product (h : At F j M) : HOneZero (∀ a, F a) M := by
  intro P
  letI := DistribMulAction.compHom M (inject F j)
  have t : Active (F j) M := h
  obtain ⟨z,c⟩ := local_origin (j := j) t.h1 P
  refine ⟨z,fun g => (P.changed_zero _ _).mp ?_⟩
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro k
  rcases eq_or_ne j k with rfl|ne
  · exact c _
  exact t.h0 _ (fun x =>
    (P.changeOrigin z).commute_fixed (c x) (Pi.mulSingle_commute ne x (g k)))

end QIso.Ordinary
