import Quasigroup.TestModel
import Quasigroup.SplitRows

/-! Changing the reference comparison, restricting the source
group and retaining the pure row laws before projecting again. -/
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

variable {G' : Type*} [Group G'] {H' : Type*} [Group H'] {π' : H' →* G'}
    {M : I → Type*} [∀ i, Group (M i)]
    (ρ : H' →* H) (refines : ∀ g h, π' g = π' h → π (ρ g) = π (ρ h)) (r : H)

namespace Extension.Tests

def rebase (B : Extension.Tests π J) (ρ : H' →* H)
    (refines : ∀ g h, π' g = π' h → π (ρ g) = π (ρ h)) (r : H) :
    Extension.Tests π' J where
  perm := B.perm.comp ρ
  base e := B.base (refines _ _ e)
  ok h j := B.ok (r*ρ h) j
  merge p q s i j e hp hq hs := by
    change B.perm (ρ q) i = B.perm (ρ s) j at e
    have h := B.merge _ _ _ i j (by rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,e]) hp hq hs
    rw [map_mul,map_mul,map_inv]
    convert h using 1
    group

theorem rebased (g : H') :
    (∀ j, (B.rebase ρ refines r).ok g j) ↔ ∀ j, B.ok (r*ρ g) j := Iff.rfl

end Extension.Tests

def Local (D : Extension K π) (B : Extension.Tests π J) (A : System K strip) :=
  ∀ h j, B.ok h j → ∀ x, B.ok (h*D.shift x) j ↔ read K (strip j) x ∈ A.rows j

theorem Model.local_rows (m : Model D B A) : Local D B A :=
  fun _ j h x => (B.ratio_shift D x h).trans (m.kernel x j)

namespace Local
variable (m : Local D B A)
include m

theorem model (valid : ∀ h j, ∃ x, B.ok (h*D.shift x) j) : Model D B A := by
  refine ⟨valid,?_⟩
  intro x j
  obtain ⟨y,h⟩ := valid 1 j
  exact (B.ratio_shift D x h).symm.trans (m _ j h x)

theorem rebase {E : Extension M π'} (f : ∀ i, M i →* K i)
    (includeShift : ∀ x, ρ (E.shift x) = D.shift (product f x)) :
    Local E (B.rebase ρ refines r) (A.region f) := by
  intro g j h x
  change B.ok (r*ρ (g*E.shift x)) j ↔ _
  rw [map_mul,includeShift,← mul_assoc]
  exact m _ _ h _

end Local
end QIso.Glue.Active
