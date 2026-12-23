import Quasigroup.CoarseExtension
import Quasigroup.OneRowImage

/-! Project the single-row comparison itself to the quotient group.
Surjectivity of this comparison on each surviving base fiber follows
from the corresponding fact before the split. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active.Extension
open Subgroup Diagonal Equiv
universe u v w t s r
variable {I : Type u} {T : I → Type v} [∀ i, Group (T i)]
    {G : Type t} [Group G] {H : Type s} [Group H]
    {π : H →* G} (D : Extension T π)

variable {Q : Type w} [Group Q] {q : H →* Q}

namespace LayerQuotient
variable {D} (L : D.LayerQuotient q)

variable {J : Type r} {strip : J → Finset I} {A : System T strip}
    (B : Tests π J)

include L in
theorem perm_le : q.ker ≤ B.perm.ker := by
  intro g hg
  have h := (L.kernel.le.trans D.inside) hg
  exact (B.base ((MonoidHom.mem_ker.mp h).trans (map_one π).symm)).trans (map_one _)

def rowPerm := factor q B.perm L.onto (L.perm_le B)

theorem rowPerm_apply (g : H) : L.rowPerm B (q g) = B.perm g :=
  factored _ _ _ _ _

def tests : Tests L.base J where
  perm := L.rowPerm B
  base := by
    intro a b e
    obtain ⟨g,rfl⟩ := L.onto a
    obtain ⟨h,rfl⟩ := L.onto b
    rw [L.base_eq,L.base_eq] at e
    rw [L.rowPerm_apply,L.rowPerm_apply,B.base e]
  ok a j := ∃ g, q g = a ∧ B.ok g j
  merge := by
    rintro p s t i j e ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩ ⟨c,rfl,hc⟩
    rw [L.rowPerm_apply,L.rowPerm_apply] at e
    exact ⟨_,by rw [map_mul,map_mul,map_inv],B.merge a b c i j e ha hb hc⟩

theorem valid (m : Model D B A) (a : Q) (j : J) :
    ∃ z, (L.tests B).ok (a*L.coarse.shift z) j := by
  obtain ⟨g,rfl⟩ := L.onto a
  obtain ⟨x,hx⟩ := m.perRow g j
  exact ⟨product (Active.π T) x,_,(map_mul q _ _).trans
    (congrArg (q g * ·) (L.coarse_eq x).symm),hx⟩

theorem retain (g : H) (h : ∀ j, B.ok g j) : ∀ j, (L.tests B).ok (q g) j :=
  fun j => ⟨g,rfl,h j⟩

end LayerQuotient
end QIso.Glue.Active.Extension
