import Quasigroup.UniformRoots

/-! Elementary shears between equal blocks have the two
commutations and the three-index commutator relation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest.Uniform
open Corners Module
universe u v w d
variable {I : Type v} {B : Type w} [AddCommGroup B]
    {K : Type d} [Field K] [Module K B] {C : Type u} [Group C]
    [DistribMulAction C (Blocks (fun _ : I => B))] {i j k : I}
    {d : I → C} {A : End K B}

variable (R : Roots K (fun _ : I => B) C)

def step (i j : I) : C := if e : i ≠ j then R.root i j e 1 else 1

theorem step_eq (e : i ≠ j) : step R i j = R.root i j e 1 := by rw [step,dif_pos e]

theorem forward (e : i ≠ j) (v : Blocks (fun _ : I => B)) :
    step R i j • v = v+Pi.single i (v j) := by
  rw [step_eq R e,R.act]
  rfl

theorem backward (e : i ≠ j) (v : Blocks (fun _ : I => B)) :
    (step R i j)⁻¹ • v = v-Pi.single i (v j) := by
  apply inv_smul_eq_iff.mpr
  rw [forward R e,Pi.sub_apply,Pi.single_eq_of_ne e.symm,sub_zero,sub_add_cancel]

theorem commute {l : I} (e : i ≠ j) (f : k ≠ l) (u : j ≠ k) (v : l ≠ i) :
    Commute (step R i j) (step R k l) := by
  apply R.ext
  intro x
  rw [mul_smul,mul_smul,forward R e,forward R f,forward R f,forward R e,Pi.add_apply,
    Pi.add_apply,Pi.single_eq_of_ne u,Pi.single_eq_of_ne v,add_zero,add_zero]
  abel

theorem target (e : i ≠ j) (f : i ≠ k) :
    Commute (step R i j) (step R i k) := commute R e f e.symm f.symm

theorem source (e : i ≠ j) (f : j ≠ k) :
    Commute (step R i j) (step R k j) := commute R e f.symm f e.symm

theorem chain (e : i ≠ j) (f : i ≠ k) (w : j ≠ k) :
    ⁅step R i k,step R k j⁆ = step R i j := by
  have p : step R i k * step R k j = step R k j * (step R i j * step R i k) := by
    rw [step_eq R f,step_eq R w.symm,step_eq R e]
    exact R.product f 1 w.symm e 1
  rw [commutatorElement_def,p,←mul_assoc,mul_inv_cancel_right,←(source R e w).eq,
    mul_inv_cancel_right]

theorem at_first (e : i ≠ j) (v : Blocks (fun _ : I => B)) :
    (swapWord (step R) i j • v) i = v j := by
  simp only [swapWord,mul_smul,forward R e,backward R e.symm,Pi.add_apply,
    Pi.sub_apply,Pi.single_eq_of_ne e,Pi.single_eq_of_ne e.symm,Pi.single_eq_same]
  abel

theorem at_second (e : i ≠ j) (v : Blocks (fun _ : I => B)) :
    (swapWord (step R) i j • v) j = -v i := by
  simp only [swapWord,mul_smul,forward R e,backward R e.symm,Pi.add_apply,
    Pi.sub_apply,Pi.single_eq_of_ne e.symm,Pi.single_eq_same]
  abel

theorem other (e : i ≠ j) (f : k ≠ i) (w : k ≠ j) (v : Blocks (fun _ : I => B)) :
    (swapWord (step R) i j • v) k = v k := by
  simp only [swapWord,mul_smul,forward R e,backward R e.symm,Pi.add_apply,
    Pi.sub_apply,Pi.single_eq_of_ne f,Pi.single_eq_of_ne w,add_zero,sub_zero]

end QIso.BlockTest.Uniform
