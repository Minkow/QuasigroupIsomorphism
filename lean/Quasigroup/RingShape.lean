import Quasigroup.PrimitiveCenters

/-! An auxiliary product decomposition certifies the intrinsic cuts.
Its fields need not come with preferred scalar coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CentralSplit
open MatrixCenter
universe u v w t
variable {A : Type u} [Ring A]

structure Shape (A : Type u) [Ring A] where
  n : ℕ
  K : Fin n → Type u
  fields : ∀ i, Field (K i)
  d : Fin n → ℕ
  pos : ∀ i, NeZero (d i)
  E : A ≃+* (∀ i, Mat (K i) (d i))

attribute [instance] Shape.fields Shape.pos

namespace Shape
variable (D : Shape A)

abbrev block (i : Fin D.n) := Mat (D.K i) (D.d i)

def entry (i : Fin D.n) : A →+* D.block i :=
  (Pi.evalRingHom D.block i).comp D.E.toRingHom

theorem surj (i : Fin D.n) : Function.Surjective (D.entry i) := by
  intro a
  obtain ⟨x,hx⟩ := D.E.surjective (Function.update 0 i a)
  exact ⟨x,(congrFun hx i).trans (Function.update_self _ _ _)⟩

theorem zero {x : A} (h : ∀ i, D.entry i x = 0) : x = 0 :=
  D.E.injective ((funext h : D.E x = 0).trans (map_zero D.E).symm)

variable (F : Type v) [Field F] [Algebra F A]

def onCenter (i : Fin D.n) : ↥(Subalgebra.center F A) →+* Z (D.block i) :=
  ((D.entry i).comp (Subalgebra.center F A).val.toRingHom).codRestrict (Subring.center _)
    (by
      intro x
      apply Subring.mem_center_iff.mpr
      intro y
      obtain ⟨a,rfl⟩ := D.surj i y
      change D.entry i a * D.entry i x.val = D.entry i x.val * D.entry i a
      rw [← map_mul,← map_mul,Subalgebra.mem_center_iff.mp x.property a])

def points (i : Fin D.n) : ↥(Subalgebra.center F A) →+* D.K i :=
  (scalarEquiv (D.K i) (D.d i)).symm.toRingHom.comp (D.onCenter F i)

theorem read_scalar (i : Fin D.n) (x : Subalgebra.center F A) :
    D.entry i x.val = Matrix.scalar (Fin (D.d i)) (D.points F i x) :=
  congrArg Subtype.val ((scalarEquiv (D.K i) (D.d i)).apply_symm_apply (D.onCenter F i x)).symm

theorem faithful : Detects (D.points F) := by
  intro x h
  apply Subtype.ext
  apply D.zero
  intro i
  rw [D.read_scalar F,h,map_zero]

theorem spots : Spots (D.points F) := by
  intro i
  let w : ∀ j, D.block j := Pi.single i 1
  obtain ⟨e,t⟩ := D.E.surjective w
  have inC : e ∈ Subalgebra.center F A := by
    apply Subalgebra.mem_center_iff.mpr
    intro y
    apply D.E.injective
    rw [map_mul,map_mul,t]
    funext j
    rw [Pi.mul_apply,Pi.mul_apply]
    by_cases k : j = i
    · subst j
      simp [w]
    simp [w,Pi.single_eq_of_ne k]
  let x : Subalgebra.center F A := ⟨e,inC⟩
  refine ⟨x,?_,?_⟩
  · apply (Matrix.scalar (Fin (D.d i)) : D.K i →+* D.block i).injective
    rw [← D.read_scalar F,map_one]
    exact (congrFun t i).trans (Pi.single_eq_same _ _)
  intro j ne
  apply (Matrix.scalar (Fin (D.d j)) : D.K j →+* D.block j).injective
  rw [← D.read_scalar F,map_zero]
  exact (congrFun t j).trans (Pi.single_eq_of_ne ne _)

end Shape
end QIso.CentralSplit
