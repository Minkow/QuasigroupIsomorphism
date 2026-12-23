import Quasigroup.ExplicitPositionFactors

/-! Use the natural space itself over its prime field. Each extension-field functional already has a single additive encoding. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ExplicitPosition
open Carry Wiring Wiring.Copies Short Schreier Glue
universe u v w z t r l
variable {I : Type v} {A : I → Axis.{u}} {H : I → Type w} [∀ i, Group (H i)]
    {C : Type w} [Group C] {X : Type z} {Z : Type t} {d a s : ℕ}
attribute [local instance] DiagonalAction.onPoints DiagonalAction.enumeration
open BlockTest BlockTest.Standard
open Matrix (SpecialLinearGroup)
attribute [local instance] naturalAction contra
namespace Linear
variable (K : Type u) [Field K] [Finite K] (N : Type v) [Fintype N] [DecidableEq N]

def space : Axis.{max u v} where
  V := N → K
  p := ringChar K
  prime := CharP.char_is_prime K _
  exponent x := by
    rw [← Nat.cast_smul_eq_nsmul K,CharP.cast_eq_zero K (ringChar K),zero_smul]

omit [DecidableEq N] in
theorem size : Nat.card (space K N).V = Nat.card K ^ Fintype.card N := by
  change Nat.card (N → K) = _
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α := N)]

def action : SpecialLinearGroup N K →* AddAut (space K N).V :=
  DistribMulAction.toAddAut (SpecialLinearGroup N K) (N → K)

theorem injective : Function.Injective (action K N) := by
  intro g h e
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  exact DFunLike.congr_fun e (Pi.single i 1)

theorem dualizes (g : SpecialLinearGroup N K) (f : Covector (ringChar K) (N → K)) :
    contragredient (space K N) (action K N g) f = g • f := by
  apply AddMonoidHom.ext
  intro (x : N → K)
  change f ((action K N g)⁻¹ x) = f (g⁻¹ • x)
  rw [←map_inv]
  rfl

variable [Finite X] [MulAction (SpecialLinearGroup N K) X] {b : ℝ}

theorem supported (x : X) (p : 0 ≤ b) (m : 200*(1+b) ≤ Fintype.card N)
    (q : Real.logb (Nat.card K) (Nat.card X) ≤ b*Fintype.card N) :
    Supported (space K N) (action K N) ⌊168*b⌋₊ x := by
  letI : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  obtain ⟨⟨v,f⟩,h⟩ := SmallIndex.point_tuple (K := K) (N := N) (ringChar K) x p m q
  refine ⟨v,f,fun g hv hf => h g (Prod.ext (funext hv) ?_)⟩
  funext j
  exact (dualizes K N g (f j)).symm.trans (hf j)

end Linear

end QIso.ExplicitPosition

