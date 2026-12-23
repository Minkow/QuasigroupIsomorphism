import Quasigroup.OrdinaryProduct

/-! On a fixed slot a restricted cocycle is a homomorphism to an abelian
group. For a perfect factor this kills its values without changing the origin. -/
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


theorem trivial_error (P : Patch G X) (h : Perfect (⊤ : Subgroup G))
    (idle : ∀ (g : G) (x : X), g • x = x) (g : G) : P.error g = 0 := by
  let f : G →* Multiplicative X := {
    toFun a := Multiplicative.ofAdd (P.error a)
    map_one' := congrArg Multiplicative.ofAdd P.identity
    map_mul' a b := by
      apply congrArg Multiplicative.ofAdd
      rw [P.cocycle,idle]
      rfl }
  have e : f g ∈ (⊤ : Subgroup G).map f := ⟨g,Subgroup.mem_top _,rfl⟩
  rw [(h.image f).dies,Subgroup.mem_bot] at e
  exact congrArg Multiplicative.toAdd e

omit [Finite I] in
theorem Fixed.kills (A : Fixed F j M) (perf : Perfect (⊤ : Subgroup (F j)))
    (P : Patch (∀ a, F a) M) (x : F j) : inject F j x ∈ P.homogeneous := by
  letI := DistribMulAction.compHom M (inject F j)
  exact (AllSections.onMap_error (inject F j) P x).symm.trans
    (trivial_error (AllSections.onMap (inject F j) P) perf A x)

variable (perfect : ∀ i, Perfect (⊤ : Subgroup (F i)))
include perfect

theorem fixed_all (fix : ∀ i, Fixed F i M) : HOneZero (∀ a, F a) M := by
  intro P
  refine ⟨0,fun g => (P.changed_zero _ _).mp ?_⟩
  exact Subgroup.pi_mem_of_mulSingle_mem _ (fun i => (fix i).kills (perfect i) _ _)

theorem Local.product (h : Local F j M) (fix : ∀ k, j ≠ k → Fixed F k M) :
    HOneZero (∀ a, F a) M := by
  intro P
  obtain ⟨z,c⟩ := local_origin h P
  refine ⟨z,fun g => (P.changed_zero _ _).mp ?_⟩
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro k
  rcases eq_or_ne j k with rfl|ne
  · exact c _
  exact (fix k ne).kills (perfect k) _ _

end QIso.Ordinary
