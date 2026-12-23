import Quasigroup.SteinbergWeight

/-! The signed interchange and its diagonal product have prescribed weights on the original module. Their action on lifted roots is therefore exact. -/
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

def Cover.turn (ij : i ≠ j) (t : Kˣ) : G :=
  E.root ij t * E.root ij.symm (-(t:K)⁻¹) * E.root ij t

def Cover.torus (ij : i ≠ j) (t : Kˣ) : G :=
  E.turn ij t * E.turn ij (-1)

def signs (i j : N) (t : Kˣ) (k : N) : Kˣ :=
  if k = i then -t⁻¹ else if k = j then t else 1

def scalars (i j : N) (t : Kˣ) (k : N) : Kˣ :=
  if k = i then t else if k = j then t⁻¹ else 1

theorem Cover.turn_inv (ij : i ≠ j) (t : Kˣ) : (E.turn ij t)⁻¹ = E.turn ij (-t) := by
  simp only [turn,_root_.mul_inv_rev,←E.neg,neg_neg,Units.val_neg,inv_neg,mul_assoc]

theorem Cover.identity (ij : i ≠ j) : E.torus ij 1 = 1 := by
  rw [torus,←E.turn_inv,mul_inv_cancel]

theorem Cover.turn_weight (ij : i ≠ j) (t : Kˣ) :
    Weights E (E.turn ij t) (Equiv.swap i j) (signs i j t) := by
  intro v k
  simp only [turn,map_mul,E.image,MulAction.mul_smul,Special.action]
  by_cases ki : k = i
  · subst k
    simp [signs,Ne.symm ij]
    field_simp
    ring
  by_cases kj : k = j
  · subst k
    simp [signs,ij,Ne.symm ij]
    field_simp
    ring
  simp [Equiv.swap_apply_of_ne_of_ne ki kj,signs,ki,kj]

theorem Cover.torus_weight (ij : i ≠ j) (t : Kˣ) :
    Weights E (E.torus ij t) (Equiv.refl N) (scalars i j t) := by
  intro v k
  rw [torus,map_mul,MulAction.mul_smul,Equiv.refl_apply]
  have u := E.turn_weight ij t (E.π (E.turn ij (-1)) • v) (Equiv.swap i j k)
  rw [Equiv.swap_apply_self,E.turn_weight ij (-1)] at u
  rw [u]
  by_cases ki : k = i
  · subst k; simp [signs,scalars,ij.symm]
  by_cases kj : k = j
  · subst k; simp [signs,scalars,ij.symm]
  simp [Equiv.swap_apply_of_ne_of_ne ki kj,signs,scalars,ki,kj]

end QIso.Steinberg

