import Quasigroup.SolublePolicy
import Quasigroup.PrimeCut

/-! One soluble subgroup of bounded index works uniformly for every
subsequent call, without requiring normality or an independent projection. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Mixed
open Short Schreier Glue Gluing Tensor Soluble.Linear
universe u v w r t
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {C : Type w} [Group C] {D : Type r} [Group D]
    [DistribMulAction C M] [DistribMulAction D M]
    {p a b N : ℕ}

variable {H : Subgroup G} [IsSolvable H]

theorem intersection_soluble (H J : Subgroup G) [IsSolvable H] :
    IsSolvable (H.subgroupOf J) := by
  let f : H.subgroupOf J →* H :=
    (J.subtype.comp (H.subgroupOf J).subtype).codRestrict H (fun g => g.property)
  exact solvable_of_solvable_injective (f := f) fun x y e =>
    Subtype.ext (Subtype.ext (congrArg (fun a : H => (a.val : G)) e))

variable [Finite G] {d : ℕ}

theorem restriction_bound (H J : Subgroup G) : (H.subgroupOf J).index ≤ H.index := by
  change H.relIndex J ≤ _
  rw [← H.relIndex_top_right]
  exact Subgroup.relIndex_le_of_le_right le_top (by
    rw [H.relIndex_top_right]; exact Subgroup.index_ne_zero_of_finite)

variable {member : G → List G → Bool} (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)
    {test : G → Bool} (hit : ∀ g, test g = true ↔ g ∈ H) (bound : H.index ≤ b)

def inCosets : Adic.bounded G a d N b := by
  intro S _ _ size σ p _ _
  let J := groupOf S
  let L := H.subgroupOf J
  haveI : IsSolvable L := intersection_soluble H J
  let m := fun (g : J) (U : List J) => member g.val (U.map J.subtype)
  have t : ∀ g U, m g U = true ↔ g ∈ groupOf U := Sims.member_subtype ok J
  let τ := σ.comp L.subtype
  exact ⟨L,fun g => test g.val,fun g => hit g.val,(restriction_bound H J).trans bound,
    prepared (Sims.member_subtype t L) τ size
      (solvable_of_surjective τ.rangeRestrict_surjective) p a⟩

def smallIndex : Adic.Policy G a d N :=
  Adic.byRestriction ok (inCosets ok hit bound)

end QIso.Mixed
