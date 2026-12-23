import Quasigroup.Elimination

/-! Mathematical meaning of stored centers, directions, and rows.
Only scalar addition along a column is needed from storage. -/
set_option autoImplicit false
namespace QIso.Elimination
universe u v w i t
variable {K : Type u} [Field K] {C : Type v}

open Submodule
variable {V : Type w} [AddCommGroup V] [Module K V]

structure Storage (K V C : Type*) [Field K] [AddCommGroup V] [Module K V] where
  val : C → V
  add : C → K → C → C
  law : ∀ x c y, val (add x c y) = val x + c • val y

structure Equation (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  form : V →ₗ[K] K
  rhs : K

def Equation.Holds (r : Equation K V) (x : V) := r.form x = r.rhs

namespace Storage
variable (S : Storage K V C) (r : Equation K V) (D : Flat C)

def encode : Row K C := ⟨r.form ∘ S.val,r.rhs⟩

def direction : Submodule K V := span K (S.val '' {c | c ∈ D.dirs})

def inFlat (x : V) := x - S.val D.center ∈ S.direction D

theorem center : S.inFlat D (S.val D.center) := by
  rw [inFlat,sub_self]
  exact (S.direction D).zero_mem

theorem member {y : C} (m : y ∈ D.dirs) : S.val y ∈ S.direction D :=
  subset_span ⟨_,m,rfl⟩

theorem below (A : Submodule K V) (h : ∀ y ∈ D.dirs, S.val y ∈ A) : S.direction D ≤ A :=
  span_le.mpr fun _ ⟨y,hy,e⟩ => e ▸ h y hy

theorem translate {D E : Flat C} (w : S.inFlat D (S.val E.center)) (x : V) :
    S.inFlat D x ↔ x - S.val E.center ∈ S.direction D := by
  unfold inFlat at *
  exact ⟨fun t => by simpa using (S.direction D).sub_mem t w,
    fun t => by simpa using (S.direction D).add_mem t w⟩
end Storage

end QIso.Elimination
