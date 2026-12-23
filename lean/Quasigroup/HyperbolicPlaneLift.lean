import Quasigroup.HyperbolicClassical
import Quasigroup.PlaneSites

/-! Read the positive columns and the positive coordinate probes of a two-plane matrix after an arbitrary common reindexing. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}
variable {P : Subgroup (Aut I K)} {d : Bool}
open Matrix Planes Planes.PlanarSL
variable [DecidableEq I] {D : Type w} [Fintype D] [DecidableEq D]
    (s : Shape K) (e : I ≃ Fin 2 × D) (j a : D)

def planeMap : SL K D →* Aut I K :=
  (levi s).comp (BlockTest.Standard.reindex K e).toMonoidHom

def actOn (A : PlanarSL.Small K) : Aut I K := planeMap s e (single j A)

theorem actOn_safe (A : PlanarSL.Small K) : Safe s (actOn s e j A) :=
  safe (levi_mem s _)

theorem actOn_read (A : PlanarSL.Small K) (z : V I K) (k : Fin 2) :
    (actOn s e j A z).1 (e.symm (k,a)) =
      (((if a = j then A.val else 1) : Matrix (Fin 2) _ K) *ᵥ
        fun l => z.1 (e.symm (l,a))) k := by
  have t : (actOn s e j A z).1 = (single j A).val.submatrix e e *ᵥ z.1 :=
    (levi_tracks s ((BlockTest.Standard.reindex K e) (single j A))).first z
  rw [t,submatrix_mulVec_equiv,Function.comp_apply,e.apply_symm_apply]
  exact single_action A j a (z.1 ∘ e.symm) k

theorem actOn_pos (A : PlanarSL.Small K) (k : Fin 2) :
    actOn s e j A (pos K (e.symm (k,a))) =
      high (fun i => (single j A).val (e i) (k,a)) := by
  have t : actOn s e j A (pos K (e.symm (k,a))) =
      high ((single j A).val.submatrix e e *ᵥ Pi.single (e.symm (k,a)) 1) :=
    (levi_tracks s ((BlockTest.Standard.reindex K e) (single j A))).left _
  rw [t]
  congr 1
  funext i
  rw [mulVec,dotProduct_single,mul_one,submatrix_apply,e.apply_symm_apply]

theorem actOn_neg (A : PlanarSL.Small K) (k : Fin 2) {v : V I K}
    (h : ∀ z, s.form (actOn s e j A z) v = z.1 (e.symm (k,a))) :
    actOn s e j A (neg K (e.symm (k,a))) = v := by
  apply Frame.ext_form (s := s)
  intro y
  obtain ⟨z,rfl⟩ := (actOn s e j A).surjective y
  rw [(actOn_safe s e j A).form,neg_read,h]

end QIso.Hyperbolic

