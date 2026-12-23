import Quasigroup.ParaConjugate

/-! A cocycle vanishing on the linear group is zero on all upper
parameters in degree one and an explicit coboundary there in degree two. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w r
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
    {i j k l a b : I} {x y t : K}

open Side
variable {s : Shape K} {d e : Side}

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

namespace Frame
variable (B : Frame (I := I) s G)

open Gluing Gluing.Patch
attribute [local instance] BlockTest.adjoint
attribute [local instance 2000] BlockTest.adjointSmul

theorem vector_law (P : Patch G (V I K)) (z : ∀ g, P.error (B.levi g) = 0) :
    VectorLaw s (fun X => P.error (B.radical X)) := by
  constructor
  · intro X Y m n
    rw [B.sum m n,P.cocycle,B.effect m]
  intro k i t ki Z a b
  rw [B.equivariant P z ki t Z a b,B.root]

theorem end_law (P : Patch G (A I K)) (z : ∀ g, P.error (B.levi g) = 0) :
    EndLaw s (fun X => P.error (B.radical X)) := by
  constructor
  · intro X Y m n
    rw [B.sum m n,P.cocycle]
    congr 1
    apply AddMonoidHom.ext
    intro v
    rw [BlockTest.conjugate_apply,B.inv m,B.effect m.neg,B.effect m]
    rfl
  intro k i t ki Z a b
  rw [B.equivariant P z ki t Z a b]
  apply AddMonoidHom.ext
  intro v
  rw [BlockTest.conjugate_apply,B.inverse_root,B.root]
  rfl

theorem local_vector (large : 5 ≤ Fintype.card I) (P : Patch G (V I K))
    (z : ∀ g, P.error (B.levi g) = 0) (X : Matrix I I K) (m : s.Good X) :
    P.error (B.radical X) = 0 :=
  vector_zero (B.vector_law P z) large X m

theorem local_end (large : 5 ≤ Fintype.card I) (P : Patch G (A I K))
    (z : ∀ g, P.error (B.levi g) = 0) :
    ∃ c : K, ∀ X, s.Good X → P.error (B.radical X) = B.radical X • potential c - potential c := by
  obtain ⟨c,q⟩ := upper_coboundary (B.end_law P z) large
  refine ⟨c,fun X m => ?_⟩
  rw [q X m]
  congr 1
  apply AddMonoidHom.ext
  intro v
  rw [BlockTest.conjugate_apply,B.inv m,B.effect m.neg,B.effect m]
  rfl

end Frame
end QIso.Parabolic
