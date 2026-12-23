import Quasigroup.LiftRounds

/-! Recover the source row laws from any nonempty comparison on
each row. No global comparison is needed to construct them. -/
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

def right (h : H) (j : J) := ∀ g, B.ok (g*h) j ↔ B.ok g (B.perm h j)

theorem one (j : J) : B.right 1 j := by
  intro g
  rw [mul_one,map_one,Perm.one_apply]

theorem mul {k h : H} {j : J} (a : B.right h j) (b : B.right k (B.perm h j)) :
    B.right (k*h) j := by
  intro g
  rw [← mul_assoc,a,b,map_mul,Perm.mul_apply]

theorem inv {h : H} {j : J} (a : B.right h j) : B.right h⁻¹ (B.perm h j) := by
  intro g
  rw [← a,map_inv,Perm.inv_apply_self,inv_mul_cancel_right]

theorem ratio {g h : H} {i j : J} (a : B.ok g i) (b : B.ok h j)
    (e : B.perm g i = B.perm h j) : B.right (g⁻¹*h) j := by
  intro k
  rw [map_mul,map_inv,Perm.mul_apply,← e,Perm.inv_apply_self,← mul_assoc]
  refine ⟨fun v => ?_,fun v => B.merge k g h i j e v a b⟩
  have t := B.merge _ h g j i e.symm v b a
  rwa [mul_inv_cancel_right,inv_mul_cancel_right] at t

def source : Subgroup H where
  carrier := {h | ∀ j, B.right h j}
  one_mem' := B.one
  mul_mem' := fun {k h} a b j => B.mul (b j) (a _)
  inv_mem' := fun {h} a j => by
    obtain ⟨i,rfl⟩ := (B.perm h).surjective j
    exact B.inv (a i)

theorem translate {g : H} (a : ∀ j, B.ok g j) (h : H) :
    (∀ j, B.ok h j) ↔ h ∈ coset g B.source := by
  change _ ↔ ∀ j, B.right (g⁻¹*h) j
  constructor
  · intro b j
    obtain ⟨i,hi⟩ := (B.perm g).surjective (B.perm h j)
    exact B.ratio (a i) (b j) hi
  intro d j
  have e := (d j g).mpr (a _)
  rwa [mul_inv_cancel_left] at e

theorem ratio_shift (x : ∀ i, T i) {j : J} {g : H} (a : B.ok g j) :
    B.ok (g*D.shift x) j ↔ B.right (D.shift x) j := by
  have id : B.perm (D.shift x) = 1 := (B.base ((D.projected x).trans
    (map_one π).symm)).trans (map_one B.perm)
  constructor
  · intro b
    have e := B.ratio a b (by rw [map_mul,id,mul_one])
    rwa [inv_mul_cancel_left] at e
  exact fun h => (h g).mpr (by rw [id,Perm.one_apply]; exact a)

end Tests
end QIso.Glue.Active.Extension
