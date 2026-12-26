import Supplement.LinearPair.Diagonal

/-!
# A signed cycle propagates elementary matrices

One nontrivial elementary matrix gives a nontrivial element in every
edge group of the cycle. One full edge group gives all elementary
matrices, by the commutator relation along a directed path.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LinearPair
open Matrix Subgroup BlockTest Steinberg
open BlockTest.Standard
attribute [local instance] naturalAction
universe u
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {i j k l : N} {s t : Kˣ} {σ : Equiv.Perm N} {f : N → Kˣ}
  {g : SpecialLinearGroup N K} {H : Subgroup (SpecialLinearGroup N K)}

open Finset

omit [DecidableEq N] in
theorem along (c : σ.IsCycleOn ↑(univ : Finset N)) (i : N)
    (P : N → Prop) (v : P i) (r : ∀ j, P j → P (σ j)) : ∀ j, P j := by
  have t (n : ℕ) : P ((σ^n) i) := by
    induction n with
    | zero => rw [pow_zero]; exact v
    | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact r _ ih
  intro j
  obtain ⟨n,_,rfl⟩ := c.exists_pow_eq (mem_univ i) (mem_univ j)
  exact t n

theorem close (c : σ.IsCycleOn ↑(univ : Finset N)) (d : ∀ i, i ≠ σ i)
    (m : ∀ i a, move K (d i) a ∈ H) : H = ⊤ := by
  apply generated
  intro i
  apply along c i (fun j => ∀ h : i ≠ j, ∀ a : K, move K h a ∈ H)
  · intro h
    exact (h rfl).elim
  intro j hj l a
  by_cases t : i = j
  · subst j
    exact m _ _
  rw [←mul_one a,←across l t (d j)]
  rw [commutatorElement_def]
  exact H.mul_mem (H.mul_mem (H.mul_mem (hj t a) (m j 1)) (H.inv_mem (hj t a)))
    (H.inv_mem (m j 1))

variable {h : 5 ≤ Fintype.card N} (c : σ.IsCycleOn ↑(univ : Finset N))
  (d : ∀ i, i ≠ σ i) (w : Weights (std K h) g σ f) (m : g ∈ H)
include c d w m

theorem nonzero (i : N) (x : move K (d i) 1 ∈ H) (j : N) :
    ∃ a : K, a ≠ 0 ∧ move K (d j) a ∈ H := by
  refine along c i (fun k => ∃ a : K, a ≠ 0 ∧ move K (d k) a ∈ H)
    ⟨1,one_ne_zero,x⟩ ?_ j
  rintro k ⟨a,t,y⟩
  exact ⟨_,div_ne_zero (mul_ne_zero (f k).ne_zero t) (f (σ k)).ne_zero,advance h w m (d k) y⟩

theorem full (i : N) (x : ∀ a : K, move K (d i) a ∈ H) : H = ⊤ := by
  apply close c d
  refine along c i (fun k => ∀ a : K, move K (d k) a ∈ H) x ?_
  intro k u a
  have b := advance h w m (d k) (u (a * (f (σ k) : K) / (f k : K)))
  rwa [show (f k : K) * (a * (f (σ k) : K) / (f k : K)) / (f (σ k) : K) = a by
    field_simp] at b

end QIso.Supplement.LinearPair
