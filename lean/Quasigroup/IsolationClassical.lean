import Quasigroup.IsolationProduct
import Quasigroup.HyperbolicClassical
import Quasigroup.HyperbolicSpread
import Quasigroup.CoverInput

/-! Large classical quotients are targets directly. Their universal central extensions are irrelevant for this step. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Isolation
open Subgroup Separation Cross
universe u v w z
variable {G : Type u} [Group G] {W : Type u} [Group W] {π : G →* W}
    {H U : Subgroup G} {p l a b : ℕ}

theorem from_sites {V : Type v} [Group V] {T : Type w} {t : T → V}
    (pf : Perfect (⊤ : Subgroup W)) (f : V →* W) (gen : Corners.Covers (fun i => f (t i)))
    {K : Type z} [Field K] [CharP K p] {I : Type*} [Fintype I] [DecidableEq I]
    (e : Matrix.SpecialLinearGroup I K ≃* V)
    (big : a^8 < 2^(Fintype.card I - 2)) :
    Target W p a := by
  refine ⟨pf,fourth_gap (f.comp e.toMonoidHom) ?_ big⟩
  intro H n l
  apply normal_of_sites f _ gen _ n
  rintro _ ⟨x,rfl⟩
  exact l ⟨e.symm x,congrArg f (e.apply_symm_apply x)⟩

attribute [local instance] Cover.Factor.field Cover.Factor.char

theorem of_factor (f : Cover.Factor W p a b) : Target W p a :=
  ⟨f.perfect,gap_sites f.f f.sites f.threshold⟩

end QIso.Isolation

