import Quasigroup.SteinbergDiagonal
import Quasigroup.SteinbergGrid

/-! A monomial lift carries a column stabilizer to the relabeled stabilizer. Its action on the lifted diagonal is independent of its weights. -/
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

theorem move_base (q : Weights E x σ f) (h : ∀ k ∈ S, σ k ∈ S) (hy : y ∈ E.base S i) :
    MulAut.conj x y ∈ E.base S (σ i) := by
  refine E.grid_induction (p := fun g => MulAut.conj x g ∈ E.base S (σ i)) (by simp) ?_ hy
  intro k l hk hl kl a z _ ih
  obtain ⟨li,m⟩ := Finset.mem_erase.mp hl
  rw [map_mul,q.lift]
  exact (E.base _ _).mul_mem (E.base_root (h k hk) (h l m) (σ.injective.ne li)
    (σ.injective.ne kl) _) ih

theorem diag_base (kl : k ≠ l) (s : Kˣ) (hx : x ∈ E.base S i) :
    MulAut.conj (E.torus kl s) x ∈ E.base S i := by
  have b := E.move_base (i := i) (S := S) (E.torus_weight kl s)
    (fun k h => by rw [Equiv.refl_apply]; exact h) hx
  rw [Equiv.refl_apply] at b
  exact b

theorem turn_mem (hi : i ∈ S) (hj : j ∈ S) (ik : i ≠ k) (jk : j ≠ k)
    (ij : i ≠ j) (t : Kˣ) : E.turn ij t ∈ E.base S k := by
  have r := E.base_root hi hj jk ij (t:K)
  exact (E.base _ _).mul_mem ((E.base _ _).mul_mem r
    (E.base_root hj hi ik ij.symm _)) r

theorem turn_base (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j) (s : Kˣ)
    (hx : x ∈ E.base S i) : MulAut.conj (E.turn ij s) x ∈ E.base S j := by
  have h : ∀ k ∈ S, Equiv.swap i j k ∈ S := by
    intro k hk
    by_cases ki : k = i
    · simpa [ki] using hj
    by_cases kj : k = j
    · simpa [kj] using hi
    rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    exact hk
  simpa only [Equiv.swap_apply_left] using E.move_base (E.turn_weight ij s) h hx

theorem turn_base_back (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j) (s : Kˣ)
    (hx : x ∈ E.base S i) : MulAut.conj (E.turn ij s)⁻¹ x ∈ E.base S j := by
  rw [E.turn_inv]
  exact E.turn_base hi hj ij _ hx

theorem move_diag [Finite K] (q : Weights E x σ f) (ij : i ≠ j) (s : Kˣ) :
    MulAut.conj x (E.torus ij s) = E.torus (σ.injective.ne ij) s := by
  rw [torus,map_mul,q.turn,q.turn,E.pair]
  congr 1
  apply Units.ext
  simp only [Units.val_div_eq_div_val,Units.val_mul,Units.val_neg,Units.val_one]
  field_simp

end Cover

end QIso.Steinberg

