import Quasigroup.CarryBudget

/-! Each retained additive motion is faithfully represented by a matrix over its own prime field. The dimension is the ordinary vector-space dimension. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Carry
open Finset Equiv Geometry Follow Factors
universe u v w t
variable {α G Γ Λ : Type u} [Group G] [Group Γ] [Group Λ]
  [Fintype α] {P Q : Table α} {H H' : Stage P} {K K' : Stage Q}
  {m n z k : ℕ} {b : ℝ} {A B : Subgroup (Perm α)}
open Entropy.Window
namespace Axis
variable (a : Axis.{u})

instance : Fact a.p.Prime := ⟨a.prime⟩

instance : Module (ZMod a.p) a.V := AddCommGroup.zmodModule a.exponent

instance : Module.Finite (ZMod a.p) a.V := Module.Finite.of_finite

def dim := Module.finrank (ZMod a.p) a.V

def action : AddAut a.V →* Module.End (ZMod a.p) a.V where
  toFun g := g.toAddMonoidHom.toZModLinearMap a.p
  map_one' := rfl
  map_mul' _ _ := rfl

theorem injective : Function.Injective a.action := by
  intro f g t
  exact AddEquiv.ext (fun x => LinearMap.congr_fun t x)

abbrev Ring := Matrix (Fin a.dim) (Fin a.dim) (ZMod a.p)
def coords : Module.End (ZMod a.p) a.V ≃ₐ[ZMod a.p] a.Ring :=
  LinearMap.toMatrixAlgEquiv (Module.finBasis _ _)

def matrix : AddAut a.V →* a.Ringˣ :=
  (a.coords.toAlgHom.toRingHom.toMonoidHom.comp a.action).toHomUnits

theorem faithful : Function.Injective a.matrix := by
  intro f g t
  apply a.injective
  apply a.coords.injective
  exact congrArg Units.val t

theorem size : Nat.card a.V = a.p ^ a.dim := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod a.p),Nat.card_eq_fintype_card,ZMod.card]
  rfl

theorem bits : logOrder a.V = (a.dim:ℝ)*Real.logb 2 a.p := by
  rw [logOrder,a.size,Nat.cast_pow,Real.logb_pow]

theorem log_prime : 1 ≤ Real.logb 2 a.p := by
  simpa using (logCount_two 1).symm.trans_le
    (logCount_mono (show 2^1 ≤ a.p by simpa using a.prime.two_le))

theorem dimension : (a.dim:ℝ) ≤ logOrder a.V := by
  rw [a.bits]
  exact le_mul_of_one_le_right (by positivity) a.log_prime

end Axis

end QIso.Carry

