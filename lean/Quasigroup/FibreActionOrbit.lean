import Quasigroup.FibreActionBoard

/-! The new labels are orbits of the removed kernel on the existing auxiliary labels. The descended action is induced directly and needs no lift from the new quotient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreAction
open Glue Active Equiv
universe u
variable {G H Z : Type u} [Group G] [Group H] [Group Z]
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19000
variable (B : Board H) (N : Subgroup H)

def rel : Setoid B.X where
  r x y := ∃ g ∈ N, B.act g x = y
  iseqv := {
    refl x := ⟨1,N.one_mem,by simp⟩
    symm := by
      rintro x _ ⟨g,h,rfl⟩
      exact ⟨g⁻¹,N.inv_mem h,by simp⟩
    trans := by
      rintro x _ _ ⟨g,h,rfl⟩ ⟨f,k,rfl⟩
      exact ⟨f*g,N.mul_mem k h,by simp⟩ }

abbrev Classes := Quotient (rel B N)
def name (x : B.X) : Classes B N := Quotient.mk _ x

theorem eq (x y : B.X) : name B N x = name B N y ↔ ∃ g ∈ N, B.act g x = y :=
  Quotient.eq

theorem onto : Function.Surjective (name B N) := Quotient.mk_surjective

theorem size : Nat.card (Classes B N) ≤ B.degree :=
  Nat.card_le_card_of_surjective _ (onto B N)

variable [N.Normal]

def move (g : H) : Classes B N → Classes B N :=
  Quotient.map (B.act g) (by
    rintro x _ ⟨h,e,rfl⟩
    exact ⟨g*h*g⁻¹,Subgroup.Normal.conj_mem (inferInstance : N.Normal) h e g,by simp⟩)

theorem apply (g : H) (x : B.X) : move B N g (name B N x) = name B N (B.act g x) := rfl

theorem one (x : Classes B N) : move B N 1 x = x := by
  obtain ⟨y,rfl⟩ := onto B N x
  rw [apply,map_one,Perm.one_apply]

theorem mul (g h : H) (x : Classes B N) : move B N (g*h) x = move B N g (move B N h x) := by
  obtain ⟨y,rfl⟩ := onto B N x
  rw [apply,apply,apply,map_mul,Perm.mul_apply]

end QIso.FibreAction

