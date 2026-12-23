import Quasigroup.SteinbergSeparate
import Quasigroup.SteinbergVector

/-! The pivot column is detected by one vector and the pivot row by one coordinate functional. These tests are in the cover. -/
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

theorem col_detect (hx : x ∈ E.col S i) (q : E.π x • Special.axis K i = Special.axis K i) :
    x = 1 := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases h : ∃ j ∈ S, j ≠ i
    · obtain ⟨j,hj,ji⟩ := h
      obtain ⟨a,y,hy,rfl⟩ := E.col_split ji hx
      have v := congrFun q j
      rw [map_mul,MulAction.mul_smul,E.root_action,Pi.add_apply,Pi.single_eq_same,
        E.entry_fixed (Finset.notMem_erase j S) hy,E.pivot_fixed hy,
        Special.axis,Pi.single_eq_same,mul_one] at v
      have e : a = 0 := add_left_cancel (v.trans (add_zero _).symm)
      rw [e,E.zero,one_mul] at q ⊢
      exact ih _ (Finset.erase_ssubset hj) hy q
    · exact E.col_induction (p := fun u => u = 1) rfl
        (fun {k} hk ki => (h ⟨k,hk,ki⟩).elim) hx

theorem row_detect (hx : x ∈ E.row S i) (q : ∀ v : N → K, (E.π x • v) i = v i) :
    x = 1 := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases h : ∃ j ∈ S, i ≠ j
    · obtain ⟨j,hj,ij⟩ := h
      obtain ⟨a,y,hy,rfl⟩ := E.row_split ij hx
      have v := q (Special.axis K j)
      rw [map_mul,MulAction.mul_smul,E.grid_axis (Finset.notMem_erase j S) hy,
        E.root_action,Pi.add_apply,Pi.single_eq_same,Special.axis,Pi.single_eq_same,mul_one] at v
      have e : a = 0 := add_left_cancel (v.trans (add_zero _).symm)
      rw [e,E.zero,one_mul] at q ⊢
      exact ih _ (Finset.erase_ssubset hj) hy q
    · exact E.row_induction (p := fun u => u = 1) rfl
        (fun {k} hk ik => (h ⟨k,hk,ik⟩).elim) hx

end Cover

end QIso.Steinberg

