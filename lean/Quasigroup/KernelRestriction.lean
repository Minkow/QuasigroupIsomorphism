import Quasigroup.ShortAnswer
import Quasigroup.FlagInheritance
import Quasigroup.SubgroupCalls
import Quasigroup.DescentCost

/-! After the first transporter succeeds the new group J is a
subgroup of G. The small-layer flag may only be valid on H.
Restrict at that point to H ∩ J, charging the original index. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing
open Short Glue Schreier Tensor
universe u v w
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
    {D : AddSubgroup M} {n b t : ℕ}

theorem Stages.via {A : Type w} [Group A] [DistribMulAction A M]
    (link : ∀ a : A, ∃ g : G, ∀ v : M, a • v = g • v)
    {Y Z : AddSubgroup M} (s : Stages G b Y Z n) : Stages A b Y Z n := by
  induction s with
  | same => exact .same
  | extend h le cost _ ih =>
    refine .extend ?_ le cost ih
    intro a v hv
    obtain ⟨g,e⟩ := link a
    rw [e]
    exact h g _ hv

structure Tail (h : InvariantUnder G D) (n b t : ℕ) where
  H : Subgroup G
  index : H.index ≤ t
  steps : ℕ
  count : steps ≤ n
  stages : letI := Section.subAction h
           Stages H b (⊥ : AddSubgroup D) ⊤ steps

namespace Tail
variable {h : InvariantUnder G D} (T : Tail h n b t) (P : Patch G M)

abbrev U := T.H.subgroupOf (P.through h)

theorem small [Finite G] (S : List (P.through h)) : Small (groupOf S) (T.U P) t := by
  refine by_values (fun g : P.through h => (g.val : G ⧸ T.H)) T.index ?_
  intro x _ y _ e
  exact (show y.val⁻¹*x.val ∈ T.H from QuotientGroup.eq.mp e.symm)

def split [Finite G] (S : List (P.through h)) (gen : groupOf S = ⊤) :
    Patch.Restriction (T.U P) S t :=
  Patch.buildRestriction _ (fun g => decide (g ∈ T.U P)) S t
    (fun _ => decide_eq_true_iff) gen (T.small P S)

theorem inherited : letI := P.subaction h
    Stages (T.U P) b (⊥ : AddSubgroup D) ⊤ T.steps := by
  letI := Section.subAction h
  letI := P.subaction h
  exact T.stages.via (fun a : T.U P => ⟨⟨a.val.val,a.property⟩,fun _ => rfl⟩)

def program (v : D) : letI := P.subaction h
    ((P.restricted h).on (T.U P)).Program v T.steps b :=
  letI := P.subaction h
  ((P.restricted h).on (T.U P)).program v (T.inherited P)

def merge [Finite G] (S : List (P.through h)) (gen : groupOf S = ⊤) (v : D) :
    letI := P.subaction h
    (P.restricted h).Solution v := by
  letI := P.subaction h
  let R := T.split P S gen
  exact R.merge _ v (fun y => (T.program P y).solve R.generators R.generates)

theorem merge_size [Finite G] (S : List (P.through h)) (gen : groupOf S = ⊤) (v : D) :
    (T.merge P S gen v).val.number ≤ Nat.log2 (Nat.card (T.U P)) + (t-1) := by
  letI := P.subaction h
  let R := T.split P S gen
  exact R.output (P.restricted h) v (fun y => (T.program P y).solve R.generators R.generates)
    (fun y => Patch.program_size _ (T.program P y) _ (fun _ _ => decide_eq_true_iff) _ R.generates)

def finalStep [Finite G] : P.OnSubspace h := by
  intro S gen
  let a := Short.subset S
  exact T.merge P a.choose (a.choose_spec.2.1.trans gen)

end Tail
end QIso.Gluing
