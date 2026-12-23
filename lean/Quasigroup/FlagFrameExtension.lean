import Quasigroup.FlagFrameImages

/-! Construct representatives by basis extension on a single signed factor. These extensions are independent of the two original colorings. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable (B : Axis.{u}) {m n d : ℕ} {τ : ℝ}
open Wiring.Copies Finset Concentration

open Module

theorem original {x : Fin m → B.V} (h : LinearIndependent (ZMod B.p) x) (i : Fin m) :
    Basis.sumExtend h (.inl i) = x i := by
  rw [Basis.sumExtend,Basis.reindex_apply]
  exact Basis.extend_apply_self _ _

theorem name_rep {x y : Fin m → B.V} (h : LinearIndependent (ZMod B.p) x)
    (k : LinearIndependent (ZMod B.p) y) : ∃ g : AddAut B.V, g ∘ x = y := by
  letI := Fintype.ofFinite (Basis.sumExtendIndex h)
  letI := Fintype.ofFinite (Basis.sumExtendIndex k)
  have eq := Fintype.card_congr ((Basis.sumExtend h).indexEquiv (Basis.sumExtend k))
  rw [Fintype.card_sum,Fintype.card_sum] at eq
  let e := Equiv.sumCongr (Equiv.refl (Fin m)) (Fintype.equivOfCardEq (Nat.add_left_cancel eq))
  refine ⟨((Basis.sumExtend h).equiv (Basis.sumExtend k) e).toAddEquiv,?_⟩
  funext i
  have u := (Basis.sumExtend h).equiv_apply (.inl i) (Basis.sumExtend k) e
  rw [original B h] at u
  exact u.trans (original B k i)

theorem unorient (s : Bool) : Function.Surjective (orientedAction B s) := by
  cases s with
  | false => exact fun g => ⟨g,rfl⟩
  | true =>
    intro g
    let f : AddAut B.V := (reflexive B).trans
      ((Thinning.dualMap B.p g).trans (reflexive B).symm)
    refine ⟨f,(determines B f g ?_).symm⟩
    intro x y
    have e := Cluster.square g (AddEquiv.refl (ZMod B.p)) (reflexive B x) y
    change reflexive B (f x) (g y) = _
    rw [show reflexive B (f x) = Thinning.dualMap B.p g (reflexive B x) from
      (reflexive B).apply_symm_apply _]
    exact e

end QIso.FlagFrame

