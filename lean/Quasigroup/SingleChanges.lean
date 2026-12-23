import Quasigroup.ComponentMasks

/-! Varying one legal root choice at a time suffices to generate
the full kernel. A component need not project onto its root factor. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Subgroup Factors Diagonal Consistency
universe u v w t s r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I}

variable {G : Type t} [Group G] {H : Type s} [Group H]
    {π : H →* G} {D : Extension K π} {B : Extension.Tests π J} {A : System K strip}

namespace SimpleBuild
variable (F : SimpleBuild K) [Fintype I] [Nonempty J] (full : A.Full)



abbrev Menu := Σ q, (F.network full 1).Options q

def single (m : F.Menu full) : A.kernel :=
  F.mask full {m.fst} ((F.kernel full).symm m.snd.property.choose)

theorem single_read (x : A.kernel) (q : F.Blocks full) :
    F.single full ⟨q,(F.network full 1).read (F.kernel full x) q⟩ = F.mask full {q} x := by
  let N := F.network full 1
  let v := N.read (F.kernel full x) q
  let y := (F.kernel full).symm v.property.choose
  have eq : (F.kernel full y).val q.out = (F.kernel full x).val q.out := by
    rw [show F.kernel full y = _ from (F.kernel full).apply_symm_apply v.property.choose]
    exact v.property.choose_spec
  change F.mask full {q} y = _
  apply F.faithful
  funext i
  rw [F.masked,F.masked]
  split
  next h => exact N.agree _ _ ((N.out q).trans (Finset.mem_singleton.mp h).symm) eq
  rfl

theorem closure :
    Subgroup.closure (Set.range (F.single full)) = ⊤ := by
  apply top_unique
  intro x _
  letI := Fintype.ofFinite (F.Blocks full)
  suffices ∀ X, F.mask full X x ∈ Subgroup.closure (Set.range (F.single full)) by
    simpa only [F.all_mask] using this Finset.univ
  intro X
  induction X using Finset.induction_on with
  | empty =>
    rw [F.no_mask]
    exact Subgroup.one_mem _
  | @insert q X h ih =>
    rw [F.add_mask _ _ _ h]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨_,F.single_read full x q⟩) ih

end SimpleBuild
end QIso.Glue.Active
