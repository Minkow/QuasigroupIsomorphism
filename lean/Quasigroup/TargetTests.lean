import Quasigroup.TestModel

/-! Change a row index from its source to its target. The target
form is used in the elementary abelian cocycle. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active.Extension
open Subgroup Diagonal Equiv
universe u v w t s r
variable {I : Type u} {T : I → Type v} [∀ i, Group (T i)]
    {G : Type t} [Group G] {H : Type s} [Group H]
    {π : H →* G} (D : Extension T π)

variable {J : Type w} (B : Tests π J)

namespace Tests

def back (g : H) (j : J) : J := (B.perm g).symm j

theorem back_one : B.back 1 = _root_.id := by
  funext j
  rw [back,map_one]
  rfl

theorem back_mul (g h : H) : B.back (g*h) = B.back h ∘ B.back g := by
  funext j
  rw [back,map_mul]
  rfl

theorem back_inv (g : H) (j : J) : B.back g⁻¹ (B.back g j) = j := by
  rw [← Function.comp_apply (f := B.back g⁻¹),← B.back_mul,mul_inv_cancel,B.back_one]
  rfl

theorem back_equal {g h : H} (e : π g = π h) : B.back g = B.back h := by
  funext j
  rw [back,back,B.base e]

theorem back_shift (x : ∀ i, T i) : B.back (D.shift x) = _root_.id :=
  (B.back_equal ((D.projected x).trans (map_one π).symm)).trans B.back_one

theorem forwards (g : H) (j : J) : B.perm g (B.back g j) = j :=
  (B.perm g).apply_symm_apply j

def target (g : H) (j : J) := B.ok g (B.back g j)
def pass (g : H) (j : J) := B.right g (B.back g j)

theorem together (g h : H) (j : J) (a : B.pass g j) (b : B.pass h (B.back g j)) :
    B.pass (g*h) j := by
  rw [pass,B.back_mul,Function.comp_apply]
  apply B.mul b
  rw [B.forwards]
  exact a

theorem reverse (g : H) (j : J) (a : B.pass g j) : B.pass g⁻¹ (B.back g j) := by
  have h := B.inv a
  rw [B.forwards] at h
  rwa [pass,B.back_inv]

theorem next (g h : H) (j : J) (a : B.target g j) (b : B.pass h (B.back g j)) :
    B.target (g*h) j := by
  rw [target,B.back_mul,Function.comp_apply]
  apply (b g).mpr
  rw [B.forwards]
  exact a

theorem diff (g h : H) (j : J) (a : B.target g j) (b : B.target h j) :
    B.pass (g⁻¹*h) (B.back g j) := by
  rw [pass,B.back_mul,Function.comp_apply,B.back_inv]
  exact B.ratio a b ((B.forwards _ _).trans (B.forwards _ _).symm)

theorem all_iff (g : H) : (∀ j, B.target g j) ↔ ∀ j, B.ok g j :=
  ⟨fun h j => by simpa only [target,back,Equiv.symm_apply_apply] using h (B.perm g j),
    fun h _ => h _⟩

theorem pass_iff (g : H) : (∀ j, B.pass g j) ↔ g ∈ B.source :=
  ⟨fun h j => by simpa only [pass,back,Equiv.symm_apply_apply] using h (B.perm g j),
    fun h _ => h _⟩

end Tests
end QIso.Glue.Active.Extension
