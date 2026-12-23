import Quasigroup.ProjectTests
import Quasigroup.ReturnSimple

/-! The unknown-base pair test computes the projection of the
transporter. Pull back the returned representative and generators. -/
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



def projection (D : Extension K π) (B : Extension.Tests π J) (n : ℕ) : Set G :=
  {b | ∃ g, π g = b ∧ ∀ i, ∃ a, stage ((F.flat D).relation B g) n i i a a}

variable (m : Model D B A)
include m

include full in
theorem projected [Fintype H] :
    ∃ n ≤ (Fintype.card F.Index)^4 * (Nat.log 2 ((Fintype.card H)^3)+1),
      F.projection D B n = B.image := by
  obtain ⟨n,bound,ok⟩ := F.moving m full
  refine ⟨n,bound,?_⟩
  ext b
  constructor
  · rintro ⟨g,rfl,valid⟩
    exact (ok g).mpr valid
  rintro ⟨h,rfl,valid⟩
  exact ⟨h,rfl,(ok h).mp ⟨h,rfl,valid⟩⟩

theorem recover {b : G} {S : Set G} (eq : B.image = coset b (Subgroup.closure S)) :
    ∃ (r : H) (f : ↥S → H), π r = b ∧ (∀ j, B.ok r j) ∧
      (∀ s, π (f s) = b*s.val ∧ ∀ j, B.ok (f s) j) ∧
      (∀ h, (∀ j, B.ok h j) ↔
        h ∈ coset r (Subgroup.closure (Set.range (fun s => r⁻¹*f s) ∪ F.changes full D))) := by
  obtain ⟨r,f,base,ok,gen,legal,covers⟩ := B.compare_lifts eq
  exact ⟨r,f,base,ok,gen,F.return_coset full m _ legal covers ok⟩

end SimpleBuild
end QIso.Glue.Active
