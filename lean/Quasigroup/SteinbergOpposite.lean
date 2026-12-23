import Quasigroup.SteinbergConjugation
import Quasigroup.SteinbergSeparate

/-! Resolving an opposite root by splitting off the only relevant coefficient. The other letters either preserve its column or are transferred using a single division. -/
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

theorem off_column (hx : x ∈ E.col (S.erase j) i) (hy : y ∈ E.col S j) :
    MulAut.conj x y ∈ E.col S j := by
  refine E.col_induction (p := fun g => MulAut.conj g y ∈ E.col S j)
    (by simpa using hy) ?_ hx
  intro k hk ki a z _ ih
  obtain ⟨kj,h⟩ := Finset.mem_erase.mp hk
  rw [map_mul,MulAut.mul_apply]
  exact E.push_col h kj ki a ih

theorem transfer_quiet (ki : k ≠ i) (kj : k ≠ j) (a : K) (hx : x ∈ E.col (S.erase i) j) :
    MulAut.conj x (E.root ki a) = E.root ki a := by
  refine E.col_induction (p := fun g => MulAut.conj g (E.root ki a) = E.root ki a)
    (by simp) ?_ hx
  intro l hl lj b z _ ih
  rw [map_mul,MulAut.mul_apply,ih,E.conj_quiet lj ki (Finset.mem_erase.mp hl).1 kj.symm]

theorem transfer (ji : j ≠ i) (a : K) (ha : a ≠ 0) (hx : x ∈ E.col (S.erase j) i) :
    ∃ y ∈ E.col (S.erase i) j, x * E.root ji a = MulAut.conj y (E.root ji a) := by
  refine E.col_induction (p := fun g => ∃ y ∈ E.col (S.erase i) j,
    g * E.root ji a = MulAut.conj y (E.root ji a)) ⟨1,one_mem _,by simp⟩ ?_ hx
  rintro k hk ki b z _ ⟨y,hy,e⟩
  obtain ⟨kj,h⟩ := Finset.mem_erase.mp hk
  refine ⟨_,(E.col _ _).mul_mem hy (E.col_root (Finset.mem_erase.mpr ⟨ki,h⟩) kj (b/a)),?_⟩
  rw [mul_assoc,e,map_mul,MulAut.mul_apply,E.conj_left ki kj ji,div_mul_cancel₀ b ha,
    map_mul,E.transfer_quiet ki kj b hy]

end Cover

end QIso.Steinberg

