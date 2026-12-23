import Quasigroup.PlaneSystem
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! The symmetry exchanging arbitrary pairs of individual planes
has determinant one. This uses the two-dimensional plane size. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Planes
universe u v w z
variable {I : Type u} {K : Type v}

namespace PlanarSL
open Matrix
variable {D : Type w} [Fintype D] [DecidableEq D] [Field K]

abbrev SL (K : Type v) [Field K] (D : Type w) [Fintype D] [DecidableEq D] :=
  SpecialLinearGroup (Fin 2 × D) K

abbrev Small (K : Type v) [Field K] := SpecialLinearGroup (Fin 2) K

def diagonal : (D → Small K) →* SL K D where
  toFun f := ⟨blockDiagonal (fun i => (f i).val),by
    rw [det_blockDiagonal]
    exact Finset.prod_eq_one (fun i _ => (f i).property)⟩
  map_one' := Subtype.ext blockDiagonal_one
  map_mul' a b := Subtype.ext (blockDiagonal_mul (fun i => (a i).val) (fun i => (b i).val))

def single (i : D) : Small K →* SL K D := diagonal.comp (MonoidHom.mulSingle (fun _ : D => Small K) i)

theorem together (u : Small K) (i j : D) : Commute (single i u) (single j u) := by
  change Commute (diagonal (D := D) (K := K) (Pi.mulSingle (M := fun _ : D => Small K) i u)) (diagonal (Pi.mulSingle (M := fun _ : D => Small K) j u))
  apply Commute.map
  change Pi.mulSingle (M := fun _ : D => Small K) i u * Pi.mulSingle (M := fun _ : D => Small K) j u = Pi.mulSingle (M := fun _ : D => Small K) j u * Pi.mulSingle (M := fun _ : D => Small K) i u
  funext k
  rw [Pi.mul_apply,Pi.mul_apply]
  by_cases a : k = i
  · by_cases b : k = j
    · rw [←a,←b]
    rw [Pi.mulSingle_eq_of_ne b,mul_one,one_mul]
  rw [Pi.mulSingle_eq_of_ne a,mul_one,one_mul]

def both (σ : Equiv.Perm D) : Equiv.Perm (Fin 2 × D) :=
  Equiv.prodCongrRight (fun _ => σ)

theorem plus (σ : Equiv.Perm D) : Equiv.Perm.sign (both σ) = 1 := by
  rw [both,Equiv.Perm.sign_prodCongrRight,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Int.units_sq]

def exchange (K : Type v) [Field K] (σ : Equiv.Perm D) : SL K D :=
  ⟨(1 : Matrix _ _ K).submatrix (both σ) id,by rw [det_permute,plus]; simp⟩

theorem entries (u : Small K) (i : D) (l k : Fin 2) (a b : D) :
    (single i u).val (l,a) (k,b) =
      if a = b then (if a = i then u.val l k else (1 : Matrix _ _ K) l k) else 0 := by
  change (blockDiagonal (fun j => (Pi.mulSingle (M := fun _ : D => Small K) i u j).val)) _ _ = _
  rw [blockDiagonal_apply]
  by_cases t : a = i
  · subst a; simp
  simp [t]

theorem swap (σ : Equiv.Perm D) (u : Small K) (i : D) :
    single i u * exchange K σ = exchange K σ * single (σ i) u := by
  apply Subtype.ext
  change (single i u).val * (1 : Matrix _ _ K).submatrix (both σ) id =
    (1 : Matrix _ _ K).submatrix (both σ) (Equiv.refl _) * (single (σ i) u).val
  rw [mul_submatrix_one,one_submatrix_mul]
  ext ⟨l,a⟩ ⟨k,b⟩
  change (single i u).val (l,a) (k,σ.symm b) = (single (σ i) u).val (l,σ a) (k,b)
  simp only [entries,Equiv.eq_symm_apply,Equiv.apply_eq_iff_eq]

end PlanarSL
end QIso.Planes
