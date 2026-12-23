import Quasigroup.PlaneLinear
import Quasigroup.SLReindex

/-! Regroup the plane labels as m four-dimensional spaces. The
action of a single plane is read directly from the matrix entries. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Planes
universe u v w z
variable {I : Type u} {K : Type v}

namespace PlanarSL
open Matrix BlockTest BlockTest.Standard
variable [Field K] [Fintype I] {p : ℕ} {i j : I}

abbrev Four := Fin 2 × Bool
abbrev Quad (K : Type v) := Four → K
abbrev J (I : Type u) (_ : I) := Four
abbrev Full (K : Type v) [Field K] (I : Type u) [Fintype I] := GroupOf K (J I)

def groupBy (I : Type u) : Sigma (J I) ≃ Fin 2 × PairIndex I where
  toFun x := (x.2.1,x.2.2,x.1)
  invFun x := ⟨x.2.2,x.1,x.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

def regroup (K : Type v) [Field K] (I : Type u) [Fintype I] :
    SL K (PairIndex I) ≃* Full K I := Standard.reindex K (groupBy I)

theorem single_action {D : Type*} [Fintype D] [DecidableEq D]
    (A : Small K) (i j : D) (v : Fin 2 × D → K) (k : Fin 2) :
    ((single i A).val *ᵥ v) (k,j) =
      (((if j = i then A.val else 1) : Matrix (Fin 2) _ K) *ᵥ fun l => v (l,j)) k := by
  rw [mulVec,dotProduct,mulVec,dotProduct,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_eq_single j]
  · rw [entries,if_pos rfl]
    split <;> rfl
  · intro a _ h
    rw [entries,if_neg h.symm,zero_mul]
  simp

attribute [local instance] action

theorem on_plane (A : Small K) (i j : PairIndex I) (v : Space K (J I)) (k : Fin 2) :
    (regroup K I (single i A) • v) j.2 (k,j.1) =
      (((if j = i then A.val else 1) : Matrix (Fin 2) _ K) *ᵥ
        fun l => v j.2 (l,j.1)) k := by
  rw [acts]
  change ((single i A).val.submatrix (groupBy I) (groupBy I) *ᵥ
    (rearrange K (J I)).symm v) ⟨j.2,k,j.1⟩ = _
  rw [submatrix_mulVec_equiv,Function.comp_apply]
  exact single_action A i j _ k

def fourTest (K : Type v) [Field K] (p : ℕ) (i : I) : Full K I :=
  regroup K I (test K p i)

def planeSystem (K : Type v) [Field K] (I : Type u) [Fintype I] (p : ℕ) :
    System (fourTest (I := I) K p) p :=
  (system K I p).map (regroup K I).toMonoidHom

end PlanarSL
end QIso.Planes
