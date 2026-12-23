import Quasigroup.TestModel

/-! Complete the nonabelian moving-base criterion for active rows. -/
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
variable (F : SimpleBuild K)

def flat (D : Extension K π) : Extension F.Factor π where
  shift := D.shift.comp F.pack.symm.toMonoidHom
  inj := D.inj.comp F.pack.symm.injective
  fiber g := by
    rw [D.fiber]
    exact ⟨fun ⟨x,e⟩ => ⟨F.pack x,by
        change D.shift (F.pack.symm (F.pack x)) = g
        rwa [F.pack.symm_apply_apply]⟩,
      fun ⟨x,e⟩ => ⟨F.pack.symm x,e⟩⟩

variable (m : Model D B A) (full : A.Full)

theorem describes (g : H) :
    (F.flat D).Describes B (F.rows full (m.offset g)) g := by
  intro j x
  obtain ⟨y,rfl⟩ := F.pack.surjective x
  change B.ok (g*D.shift (F.pack.symm (F.pack y))) j ↔ _
  rw [F.pack.symm_apply_apply,m.fixed,A.pad_translated]
  refine exists_congr fun z => ?_
  have eq (i : F.Index) :
      (F.rows full (m.offset g)).shift j i * (F.rows full (m.offset g)).π j i z =
        F.pack (System.extend (strip j) (m.offset g j)*z.val) i := by rw [map_mul]; rfl
  simp only [eq,← funext_iff,F.pack.injective.eq_iff]

variable [Fintype I] [Nonempty J] [Fintype H]

include m full in
theorem moving :
    ∃ n ≤ (Fintype.card F.Index)^4 * (Nat.log 2 ((Fintype.card H)^3)+1),
      ∀ g, (∃ h, π h = π g ∧ ∀ j, B.ok h j) ↔
        ∀ i, ∃ a, stage ((F.flat D).relation B g) n i i a a :=
  (F.flat D).simultaneous (U := fun j => ↥(A.pad j)) B (fun i => F.nonab i.fst i.snd)
    (fun g => ⟨_,F.describes m full g⟩)

end SimpleBuild
end QIso.Glue.Active
