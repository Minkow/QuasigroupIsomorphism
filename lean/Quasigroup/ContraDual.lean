import Quasigroup.BlockFilter

/-! On the additive dual, a block polynomial is read on the
inverse action. The result does not use diagonalizability. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest
open Gluing Patch
universe u v w d
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {g h : G}

abbrev Covector (p : ℕ) (V : Type*) [AddCommGroup V] := V →+ ZMod p

variable {p : ℕ} {a : Shape}

def contra (p : ℕ) (V : Type*) [AddCommGroup V] [DistribMulAction G V] :
    DistribMulAction G (Covector p V) where
  smul g f := f.comp (linear V g⁻¹)
  smul_add _ _ _ := rfl
  smul_zero _ := rfl
  one_smul f := by
    apply DFunLike.ext
    intro x
    change f ((1 : G)⁻¹ • x) = f x
    rw [inv_one,one_smul]
  mul_smul g h f := by
    apply DFunLike.ext
    intro x
    change f ((g*h)⁻¹ • x) = f (h⁻¹ • g⁻¹ • x)
    rw [mul_inv_rev,mul_smul]

attribute [local instance] contra

theorem contra_apply (g : G) (f : Covector p V) (x : V) :
    (g • f) x = f (g⁻¹ • x) := rfl

theorem contra_project (a : Shape) (g : G) (f : Covector p V) (x : V) :
    project a g (Covector p V) f x = f (project a g⁻¹ V x) := by
  let l : AddMonoid.End (Covector p V) →+ ZMod p :=
    (AddMonoidHom.eval x).comp (AddMonoidHom.eval f)
  let r : AddMonoid.End V →+ ZMod p := f.comp (AddMonoidHom.eval x)
  apply a.keep_equal (x := linear (Covector p V) g) (y := linear V g⁻¹) l r
  intro n
  change ((linear (Covector p V) g ^ n) f) x = f ((linear V g⁻¹ ^ n) x)
  rw [power_linear,power_linear,contra_apply,inv_pow]

end QIso.BlockTest
