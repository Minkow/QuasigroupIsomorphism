import Quasigroup.SteinbergGrid

/-! One coefficient can be extracted with no central remainder. The remaining word omits its index. -/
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

theorem col_split (ji : j ≠ i) (hx : x ∈ E.col S i) :
    ∃ (a : K) (y : G), y ∈ E.col (S.erase j) i ∧ x = E.root ji a * y := by
  refine E.col_induction (p := fun g => ∃ (a : K) (y : G), y ∈ E.col (S.erase j) i ∧
    g = E.root ji a * y) ⟨0,1,one_mem _,by rw [E.zero,one_mul]⟩ ?_ hx
  rintro k hk ki b _ _ ⟨a,y,hy,rfl⟩
  by_cases kj : k = j
  · subst k
    exact ⟨b+a,y,hy,by rw [E.add,mul_assoc]⟩
  refine ⟨a,_,(E.col _ i).mul_mem (E.col_root (Finset.mem_erase.mpr ⟨kj,hk⟩) ki b) hy,?_⟩
  rw [←mul_assoc,(E.separate ki ji ki ji.symm b a).eq,mul_assoc]

theorem col_split_last (ji : j ≠ i) (hx : x ∈ E.col S i) :
    ∃ (a : K) (y : G), y ∈ E.col (S.erase j) i ∧ x = y * E.root ji a := by
  obtain ⟨a,y,hy,h⟩ := E.col_split ji ((E.col _ _).inv_mem hx)
  exact ⟨-a,y⁻¹,(E.col _ _).inv_mem hy,by
    rw [E.neg,←_root_.mul_inv_rev,←h,inv_inv]⟩

theorem row_split (ij : i ≠ j) (hx : x ∈ E.row S i) :
    ∃ (a : K) (y : G), y ∈ E.row (S.erase j) i ∧ x = E.root ij a * y := by
  refine E.row_induction (p := fun g => ∃ (a : K) (y : G), y ∈ E.row (S.erase j) i ∧
    g = E.root ij a * y) ⟨0,1,one_mem _,by rw [E.zero,one_mul]⟩ ?_ hx
  rintro k hk ik b _ _ ⟨a,y,hy,rfl⟩
  by_cases kj : k = j
  · subst k
    exact ⟨b+a,y,hy,by rw [E.add,mul_assoc]⟩
  refine ⟨a,_,(E.row _ i).mul_mem (E.row_root (Finset.mem_erase.mpr ⟨kj,hk⟩) ik b) hy,?_⟩
  rw [←mul_assoc,(E.separate ik ij ij ik.symm b a).eq,mul_assoc]

end Cover

end QIso.Steinberg

