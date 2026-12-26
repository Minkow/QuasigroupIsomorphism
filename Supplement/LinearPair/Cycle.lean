import Supplement.LinearPair.Diagonal

/-!
# A signed cycle propagates elementary matrices

One full edge group gives all elementary matrices by conjugation
around the cycle and commutators along a directed path.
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

end QIso.Supplement.LinearPair

namespace QIso.Supplement.SL
open _root_.Matrix (SpecialLinearGroup)
open Subgroup BlockTest
universe v
variable {K T : Type v} [Field K] [Group T] {N : Type} [Fintype N] [DecidableEq N]
  {i j : N} {π : SpecialLinearGroup N K →* T}
open BlockTest.Standard
attribute [local instance] naturalAction
variable {g d s : SpecialLinearGroup N K} {σ : Equiv.Perm N} {c : N → Kˣ}
  {H : Subgroup (SpecialLinearGroup N K)}
open Finset

theorem finish (h : σ.IsCycleOn ↑(univ : Finset N)) (e : ∀ i, i ≠ σ i) (w : Signed g σ c)
    (m : g ∈ H) (i : N) (t : ∀ a : K, move K (e i) a ∈ H) : H = ⊤ := by
  apply LinearPair.close h e
  refine LinearPair.along h i (fun k => ∀ a : K, move K (e k) a ∈ H) t ?_
  intro k u a
  let b := a * (c (σ k) : K) / (c k : K)
  have r := H.mul_mem (H.mul_mem m (u b)) (H.inv_mem m)
  rw [←MulAut.conj_apply,w.move,show (c k : K) * b / (c (σ k) : K) = a by
    unfold b; field_simp] at r
  exact r

end QIso.Supplement.SL
