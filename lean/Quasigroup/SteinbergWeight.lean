import Quasigroup.SteinbergAdd
import Quasigroup.SpecialRows

/-! Monomial matrices act exactly on the lifted roots. The projected action determines the result because each root was defined by a commutator of two other roots. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Steinberg
open Matrix Subgroup BlockTest Separation Separation.Extension
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {G : Type u} [Group G] {i j k l m : N} {a b c : K} {x y z : G}
set_option maxHeartbeats 440000

variable (E : Cover N K G)
open BlockTest.Standard
attribute [local instance] naturalAction
variable {s t r : Kˣ} {σ : Equiv.Perm N} {f : N → Kˣ}

def Weights (x : G) (σ : Equiv.Perm N) (f : N → Kˣ) : Prop :=
  ∀ (v : N → K) (i : N), (E.π x • v) (σ i) = f i * v i

variable {E}
namespace Weights
variable (h : Weights E x σ f)
include h

theorem projected (ij : i ≠ j) (a : K) :
    E.π (MulAut.conj x (E.root ij a)) =
      move K (σ.injective.ne ij) ((f i : K)*a/(f j : K)) := by
  rw [MulAut.conj_apply,map_mul,map_inv,map_mul,E.image,mul_inv_eq_iff_eq_mul]
  apply Special.columns
  intro l
  rw [MulAction.mul_smul,MulAction.mul_smul]
  funext k
  obtain ⟨m,rfl⟩ := σ.surjective k
  rw [h,Special.action,Special.action,Pi.add_apply,Pi.add_apply,h,h]
  by_cases e : m = i
  · subst m
    rw [Pi.single_eq_same,Pi.single_eq_same]
    field_simp
  rw [Pi.single_eq_of_ne e,Pi.single_eq_of_ne (σ.injective.ne e),add_zero,add_zero]

theorem lift (ij : i ≠ j) (a : K) :
    MulAut.conj x (E.root ij a) =
      E.root (σ.injective.ne ij) ((f i : K)*a/(f j : K)) := by
  obtain ⟨k,ki,kj,_⟩ := Coefficient.pick4 E.room i j i j
  have t : ⁅E.root ki.symm a,E.root kj 1⁆ = E.root ij a := by rw [E.chain ij,mul_one]
  rw [←t,map_commutatorElement,E.identify _ _ (h.projected ki.symm a) (h.projected kj 1),
    E.product (σ.injective.ne ij)]
  congr 1
  field_simp

end Weights

end QIso.Steinberg

