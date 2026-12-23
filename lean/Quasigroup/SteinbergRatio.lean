import Quasigroup.SteinbergRelabel

/-! Only one diagonal is needed at the distinguished coordinate, since all alternative partners differ by a product in the base. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Steinberg
open Matrix (SpecialLinearGroup)
open Subgroup BlockTest Separation Separation.Extension
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {G : Type u} [Group G] {i j k l m : N} {a b c : K} {x y z : G}
set_option maxHeartbeats 440000

variable (E : Cover N K G)
open BlockTest.Standard
attribute [local instance] naturalAction
variable {s t r : Kˣ} {σ : Equiv.Perm N} {f : N → Kˣ}
variable {S T S' T' : Finset N} {d : N}
namespace Cover

variable [Finite K]

theorem diag_partner (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (t : Kˣ) :
    MulAut.conj (E.turn jk 1) (E.torus ij t) = E.torus ik t := by
  simpa only [Equiv.swap_apply_of_ne_of_ne ij ik,Equiv.swap_apply_left] using
    E.move_diag (E.turn_weight jk 1) ij t

theorem ratio (hj : j ∈ S) (hk : k ∈ S) (ij : i ≠ j) (ik : i ≠ k) (s : Kˣ) :
    E.torus ik s * (E.torus ij s)⁻¹ ∈ E.base S i := by
  by_cases jk : j = k
  · subst k
    rw [mul_inv_cancel]
    exact one_mem _
  have m := E.turn_mem hj hk ij.symm ik.symm jk 1
  have q := (E.base S i).mul_mem m (E.diag_base ij s ((E.base S i).inv_mem m))
  rw [←E.diag_partner ij ik jk s]
  simp only [MulAut.conj_apply,mul_assoc] at q ⊢
  exact q

def platform (S : Finset N) (ij : i ≠ j) (x : G) : Prop :=
  ∃ (s : Kˣ) (y : G), y ∈ E.base S i ∧ x = y * E.torus ij s

omit [Finite K] in
theorem ground (S : Finset N) (ij : i ≠ j) : E.platform S ij 1 :=
  ⟨1,1,one_mem _,by rw [E.identity,one_mul]⟩

omit [Finite K] in
theorem platform_base {ij : i ≠ j} (hx : x ∈ E.base S i) (hy : E.platform S ij y) :
    E.platform S ij (x*y) := by
  obtain ⟨s,z,hz,rfl⟩ := hy
  exact ⟨s,x*z,(E.base _ _).mul_mem hx hz,(mul_assoc _ _ _).symm⟩

theorem platform_diag (hj : j ∈ S) (hk : k ∈ S) {ij : i ≠ j} (ik : i ≠ k)
    (s : Kˣ) (hx : E.platform S ij x) : E.platform S ij (E.torus ik s * x) := by
  obtain ⟨t,y,hy,rfl⟩ := hx
  refine ⟨s*t,_,(E.base _ _).mul_mem (E.diag_base ik s hy) (E.ratio hj hk ij ik s),?_⟩
  simp [E.torus_mul,MulAut.conj_apply,mul_assoc]

end Cover

end QIso.Steinberg

