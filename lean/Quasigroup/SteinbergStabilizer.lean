import Quasigroup.SteinbergConjugation
import Quasigroup.SteinbergDetect

/-! The subgroup generated off one column splits into a single row followed by a smaller square block. Projection detects the row independently of the block. -/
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

theorem factor_base (hx : x ∈ E.base S i) :
    ∃ y ∈ E.row S i, ∃ z ∈ E.block (S.erase i), x = y*z := by
  refine E.grid_induction (p := fun g =>
    ∃ y ∈ E.row S i, ∃ z ∈ E.block (S.erase i), g = y*z)
    ⟨1,one_mem _,1,one_mem _,(one_mul _).symm⟩ ?_ hx
  rintro k l hk hl kl a _ _ ⟨y,hy,z,hz,rfl⟩
  obtain ⟨li,h⟩ := Finset.mem_erase.mp hl
  by_cases ki : k = i
  · subst k
    exact ⟨_,(E.row _ _).mul_mem (E.row_root h kl a) hy,z,hz,(mul_assoc _ _ _).symm⟩
  refine ⟨_,E.push_row h li kl a hy,_,(E.block _).mul_mem
    (E.grid_root (Finset.mem_erase.mpr ⟨ki,hk⟩) hl kl a) hz,?_⟩
  simp [MulAut.conj_apply,mul_assoc]

def faithful (S : Finset N) : Prop := ∀ x ∈ E.block S, E.π x = 1 → x = 1

theorem base_detect (f : E.faithful (S.erase i)) (hx : x ∈ E.base S i)
    (p : E.π x = 1) : x = 1 := by
  obtain ⟨y,hy,z,hz,rfl⟩ := E.factor_base hx
  have e : y = 1 := by
    apply E.row_detect hy
    intro v
    have q : E.π y = E.π z⁻¹ := by
      rw [map_mul] at p
      rw [map_inv]
      exact eq_inv_of_mul_eq_one_left p
    rw [q,E.entry_fixed (Finset.notMem_erase i S) ((E.block _).inv_mem hz)]
  rw [e,one_mul] at p ⊢
  exact f z hz p

end Cover

end QIso.Steinberg

