import Quasigroup.CrossLinearGap

/-! The two-site generating condition already implies normal
generation by the special linear image needed for the gap argument. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type u} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable {p l a b : ℕ}

variable {W : Type u} [Group W] {π : G →* W}

open Corners Planes.PlanarSL Weighted

theorem normal_of_sites {I V : Type*} [Group V] (f : V →* W)
    (t : I → V) (gen : Covers (fun i => f (t i))) : GeneratesNormally f := by
  intro H norm le
  apply gen
  intro i j _
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨y,rfl,_⟩
  exact commutator_le_left H ⊤ (commutator_mem_commutator
    (le (show f (t i) ∈ f.range from ⟨_,rfl⟩)) (mem_top y))

variable {K : Type v} [Field K] [CharP K p] [Fact p.Prime] {m : ℕ}
    (f : Full K (Fin m) →* W) (gen : Covers (fun i => f (fourTest K p i)))
    (cut : a^8 < 2^(4*m-2))
include gen cut

omit [Fact p.Prime] in
theorem gap_sites : Gap W p (a^4) := by
  let e := regroupSL K (N := Fin (4*m)) (Fintype.card_fin _)
  have n : GeneratesNormally (f.comp e.symm.toMonoidHom) := by
    intro H norm le
    apply normal_of_sites f _ gen _ norm
    rintro _ ⟨x,rfl⟩
    exact le ⟨e x,congrArg f (e.symm_apply_apply x)⟩
  intro Y _ _ l cop h ρ
  exact fourth_gap (p := p) (a := a) (f.comp e.symm.toMonoidHom) n
    (by rwa [Fintype.card_fin]) cop h ρ

theorem local_result [Finite G] (c : Extension.Closed W) (pf : Perfect (⊤ : Subgroup G))
    (q : G →* W) (onto : Function.Surjective q) [IsSolvable q.ker]
    (mass : Nat.card q.ker ≤ 2^a) (large : 3 ≤ m) (ratio : a*10 ≤ m^2*b) :
    IsPGroup p q.ker ∧ ClassLE q.ker (classCap b) := by
  have gap : Gap W p (a^4) := gap_sites f gen cut
  have pg := Extension.prime_kernel c (Gap.chief (Fact.out : p.Prime) gap) pf q onto mass
  let e := (QuotientGroup.quotientKerEquivOfSurjective q onto).symm
  exact ⟨pg,class_bound K (Fin m) p (e.toMonoidHom.comp f) pg (c.spans pf q onto)
    (by rwa [Fintype.card_fin]) mass (by rwa [Fintype.card_fin]) (gen.map e.toMonoidHom e.surjective)⟩

end QIso.Cross
