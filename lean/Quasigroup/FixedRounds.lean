import Quasigroup.ProjectedSimple

/-! A predetermined stopping rule. The bound uses only cardinalities.
It can be replaced by any proved upper bound. -/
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



variable (m : Model D B A) [Finite H]

omit [Fintype I] [Nonempty J] [Finite H] in
theorem decreasing (n : ℕ) : F.projection D B (n+1) ⊆ F.projection D B n := by
  rintro b ⟨g,e,h⟩
  exact ⟨g,e,fun i => let ⟨a,ha⟩ := h i; ⟨a,ha.1⟩⟩

omit [Fintype I] [Nonempty J] [Finite H] in
theorem survived (n : ℕ) : B.image ⊆ F.projection D B n := by
  rintro _ ⟨h,rfl,ok⟩
  have eq (i) : (F.flat D).same i h h :=
    ⟨1,by rw [map_one,mul_one],rfl⟩
  have all : Satisfies ((F.flat D).relation B h) (fun _ => h) := fun i j =>
    ⟨rfl,rfl,fun k => ⟨h,rfl,ok k,eq i,eq j⟩⟩
  exact ⟨h,rfl,fun i => ⟨h,survives all n i i⟩⟩

def rounds (F : SimpleBuild K) (H : Type s) :=
  (Fintype.card F.Index)^4 * (Nat.log 2 ((Nat.card H)^3)+1)

include full m in
theorem at_limit {n : ℕ} (limit : F.rounds H ≤ n) :
    F.projection D B n = B.image := by
  letI := Fintype.ofFinite H
  obtain ⟨k,hk,e⟩ := F.projected full m
  rw [rounds,Nat.card_eq_fintype_card] at limit
  have down : Antitone (F.projection D B) := antitone_nat_of_succ_le (F.decreasing)
  exact Set.Subset.antisymm ((down (hk.trans limit)).trans e.le) (F.survived _)

end SimpleBuild
end QIso.Glue.Active
