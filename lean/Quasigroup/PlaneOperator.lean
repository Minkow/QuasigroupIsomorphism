import Quasigroup.PlaneBlocks

/-! Each test acts by the same linear operator on the chosen
four-space and fixes every other coordinate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Planes
universe u v w z
variable {I : Type u} {K : Type v}

namespace PlanarSL
open Matrix BlockTest BlockTest.Standard
variable [Field K] [Fintype I] {p : ℕ} {i j : I}

abbrev rotation (K : Type v) [Field K] (p : ℕ) (b : Bool) :=
  if b then (turn K p)⁻¹ else turn K p

def quad (K : Type v) [Field K] (p : ℕ) : Module.End K (Quad K) where
  toFun v a := ((rotation K p a.2).val *ᵥ (fun l => v (l,a.2))) a.1
  map_add' x y := by
    funext a
    exact congrFun (mulVec_add (rotation K p a.2).val
      (fun l => x (l,a.2)) (fun l => y (l,a.2))) a.1
  map_smul' c x := by
    funext a
    exact congrFun (mulVec_smul (rotation K p a.2).val c (fun l => x (l,a.2))) a.1

attribute [local instance] action

theorem single_here (A : Small K) (b : Bool) (i : I) (v : Space K (J I)) (k : Fin 2) :
    (regroup K I (single (b,i) A) • v) i (k,b) = (A.val *ᵥ fun l => v i (l,b)) k := by
  simpa only [if_pos rfl] using on_plane A (b,i) (b,i) v k

theorem single_there (A : Small K) (a b : Bool) (i j : I) (v : Space K (J I)) (k : Fin 2)
    (e : (b,j) ≠ (a,i)) :
    (regroup K I (single (a,i) A) • v) j (k,b) = v j (k,b) := by
  simpa only [if_neg e,one_mulVec] using on_plane A (a,i) (b,j) v k

theorem local_effect (p : ℕ) (i : I) (v : Space K (J I)) :
    (fourTest K p i • v) i = quad K p (v i) := by
  rw [fourTest,test,←map_inv,map_mul,MulAction.mul_smul]
  funext ⟨k,b⟩
  cases b
  · rw [single_there _ true false i i _ _ (by simp),single_here]
    rfl
  rw [single_here]
  change _ = (((turn K p)⁻¹).val *ᵥ fun l => v i (l,true)) k
  have e (l : Fin 2) := single_there (turn K p) false true i i v l (by simp)
  simp only [e]

theorem distant (p : ℕ) (i : I) (v : Space K (J I)) (j : I) (ne : j ≠ i) :
    (fourTest K p i • v) j = v j := by
  rw [fourTest,test,←map_inv,map_mul,MulAction.mul_smul]
  funext ⟨k,b⟩
  rw [single_there _ true b i j _ _ (by simp [ne]),
    single_there _ false b i j _ _ (by simp [ne])]

end PlanarSL
end QIso.Planes
