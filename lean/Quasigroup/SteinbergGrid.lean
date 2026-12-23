import Quasigroup.SteinbergAdd

/-! Support sets for lifted elementary matrices. The left induction principle includes inverse letters by changing the parameter. -/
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

def grid (S T : Finset N) : Subgroup G := Subgroup.closure
  {x | ∃ i ∈ S, ∃ j ∈ T, ∃ ij : i ≠ j, ∃ a : K, x = E.root ij a}

abbrev col (S : Finset N) (j : N) := E.grid S {j}
abbrev row (S : Finset N) (i : N) := E.grid {i} S
abbrev block (S : Finset N) := E.grid S S
abbrev base (S : Finset N) (i : N) := E.grid S (S.erase i)

theorem grid_root (hi : i ∈ S) (hj : j ∈ T) (ij : i ≠ j) (a : K) :
    E.root ij a ∈ E.grid S T := subset_closure ⟨i,hi,j,hj,ij,a,rfl⟩

theorem col_root (hi : i ∈ S) (ij : i ≠ j) (a : K) :
    E.root ij a ∈ E.col S j := E.grid_root hi (Finset.mem_singleton_self _) ij a

theorem row_root (hj : j ∈ S) (ij : i ≠ j) (a : K) :
    E.root ij a ∈ E.row S i := E.grid_root (Finset.mem_singleton_self _) hj ij a

theorem base_root (hi : i ∈ S) (hj : j ∈ S) (jk : j ≠ k) (ij : i ≠ j) (a : K) :
    E.root ij a ∈ E.base S k := E.grid_root hi (Finset.mem_erase.mpr ⟨jk,hj⟩) ij a

theorem grid_mono (h : S ⊆ S') (h' : T ⊆ T') : E.grid S T ≤ E.grid S' T' := by
  apply Subgroup.closure_mono
  rintro _ ⟨i,hi,j,hj,ij,a,rfl⟩
  exact ⟨i,h hi,j,h' hj,ij,a,rfl⟩

theorem grid_induction {p : G → Prop} (one : p 1)
    (step : ∀ {k l}, k ∈ S → l ∈ T → ∀ (kl : k ≠ l) (a : K) {y},
      y ∈ E.grid S T → p y → p (E.root kl a * y)) (hx : x ∈ E.grid S T) : p x := by
  refine Subgroup.closure_induction_left (p := fun g _ => p g) one ?_ ?_ hx
  · rintro _ ⟨k,hk,l,hl,kl,a,rfl⟩ y hy ih
    exact step hk hl kl a hy ih
  · rintro _ ⟨k,hk,l,hl,kl,a,rfl⟩ y hy ih
    rw [←E.neg]
    exact step hk hl kl (-a) hy ih

theorem col_induction {p : G → Prop} (one : p 1)
    (step : ∀ {k}, k ∈ S → ∀ (ki : k ≠ i) (a : K) {y},
      y ∈ E.col S i → p y → p (E.root ki a * y)) (hx : x ∈ E.col S i) : p x := by
  refine E.grid_induction one ?_ hx
  intro k l hk hl
  obtain rfl := Finset.mem_singleton.mp hl
  exact step hk

theorem row_induction {p : G → Prop} (one : p 1)
    (step : ∀ {l}, l ∈ S → ∀ (il : i ≠ l) (a : K) {y},
      y ∈ E.row S i → p y → p (E.root il a * y)) (hx : x ∈ E.row S i) : p x := by
  refine E.grid_induction one ?_ hx
  intro k l hk hl
  obtain rfl := Finset.mem_singleton.mp hk
  exact step hl

end Cover

end QIso.Steinberg

