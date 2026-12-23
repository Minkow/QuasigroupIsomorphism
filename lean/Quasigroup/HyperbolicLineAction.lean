import Quasigroup.HyperbolicLines
import Quasigroup.SplitFrame

/-! An automorphism supported on one nonsingular line acts there by its determinant. The complementary kernel and its splitting are explicit. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

open Module LinearMap

def coordinates (s : Shape K) (w : V I K) : Glue.Frame.Pair K K (V I K) :=
  ( { toFun := fun a => a • w
      map_add' := fun _ _ => add_smul _ _ _
      map_smul' := fun _ _ => mul_smul _ _ _ },
    { toFun := fun v => s.form v w / s.form w w
      map_add' := fun x y => by rw [s.form_add,add_div]
      map_smul' := fun c x => by rw [scale,mul_div_assoc]; rfl } )

theorem splits (e : s.form w w ≠ 0) : Glue.Frame.Valid (coordinates s w) := by
  apply LinearMap.ext
  intro c
  change s.form (c • w) w / s.form w w = c
  rw [scale,mul_div_cancel_right₀ _ e]

def Along (s : Shape K) (w : V I K) (g : Aut I K) :=
  ∀ x, s.form x w = 0 → g x = x

theorem line_det (e : s.form w w ≠ 0) (f : Along s w g)
    {c : K} (u : g w = c • w) : (LinearEquiv.det g : K) = c := by
  let A := coordinates s w
  let D := (splits e).decompose
  have part (x : ↥(ker A.2)) : g x.val = x.val := by
    apply f
    have t : s.form x.val w / s.form w w = 0 := mem_ker.mp x.property
    exact (div_eq_zero_iff.mp t).resolve_right e
  have a (x : K × ↥(ker A.2)) : D.symm x = x.1 • w + x.2.val := rfl
  have eq : D.toLinearMap.comp (g.toLinearMap.comp D.symm.toLinearMap) =
      LinearMap.prodMap (c • (LinearMap.id : End K K)) (LinearMap.id : End K (ker A.2)) := by
    apply LinearMap.ext
    intro x
    change D (g (D.symm x)) = (c*x.1,x.2)
    apply D.symm.injective
    rw [D.symm_apply_apply,a,a,map_add,map_smul,part,u,smul_smul,mul_comm x.1]
  rw [LinearEquiv.coe_det,← LinearMap.det_conj g.toLinearMap D]
  change LinearMap.det (D.toLinearMap.comp (g.toLinearMap.comp D.symm.toLinearMap)) = _
  rw [eq,det_prodMap,det_smul,finrank_self,pow_one,det_id,det_id,mul_one,mul_one]

end QIso.Hyperbolic

