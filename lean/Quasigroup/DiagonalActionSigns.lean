import Quasigroup.DiagonalActionBasis

/-! The two parts of a support tuple transform in the original coordinates, including the inverse in the dual action. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.DiagonalAction
open Matrix Carry Wiring Wiring.Copies Finset
universe u v w t z
variable (B : Axis.{u}) {I : Type v} (A : I → Axis.{u}) {X : Type w}
  {d T W a n m : ℕ} {η ζ : ℝ}
open BlockTest BlockTest.Standard
attribute [local instance] naturalAction contra

theorem action (g : Special B) (x : Primal B) :
    special B g ((chart B).symm x) = (chart B).symm (g • x) := by
  apply (chart B).injective
  rw [← product,mat,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
  rfl

def covector : Covector B.p (Primal B) ≃+ (dual B).V :=
  Cluster.act (chart B).symm (AddEquiv.refl _)

theorem pairing (x : Primal B) (f : Covector B.p (Primal B)) :
    value B ((chart B).symm x) (covector B f) = f x :=
  Cluster.square (chart B).symm (AddEquiv.refl _) f x

theorem coaction (g : Special B) (f : Covector B.p (Primal B)) :
    contragredient B (special B g) (covector B f) = covector B (g • f) := by
  refine AddMonoidHom.ext fun v => ?_
  obtain ⟨u,rfl⟩ := (special B g).surjective v
  obtain ⟨x,rfl⟩ := (chart B).symm.surjective u
  change value B _ _ = value B _ _
  rw [evaluate,action,pairing,pairing,contra_apply,inv_smul_smul]

abbrev Sample (s : ℕ) := SmallIndex.Tuple B.p (ZMod B.p) (Fin B.dim) s

def part {s : ℕ} (a : ℕ) (y : Sample B s) : (b : Bool) → Fin (a+1) → (oriented B b).V
  | false,k => (chart B).symm (SmallIndex.pad (a+1) y.1 k)
  | true,k => covector B (SmallIndex.pad (a+1) y.2 k)

theorem fixed {s : ℕ} (le : s ≤ a+1) (y : Sample B s) (g : Special B)
    (h : ∀ b k, orientedAction B b (special B g) (part B a y b k) = part B a y b k) :
    g • y = y := by
  apply Prod.ext
  · funext i
    have e := h false (Fin.castLE le i)
    change special B g ((chart B).symm _) = (chart B).symm _ at e
    rw [action,SmallIndex.unpad] at e
    exact (chart B).symm.injective e
  funext i
  have e := h true (Fin.castLE le i)
  change contragredient B (special B g) (covector B _) = covector B _ at e
  rw [coaction,SmallIndex.unpad] at e
  exact (covector B).injective e

end QIso.DiagonalAction

