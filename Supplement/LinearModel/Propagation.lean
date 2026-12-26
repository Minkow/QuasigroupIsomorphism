import Supplement.LinearModel.Margins
import Supplement.Abelian.Difference

/-!
# Propagation from one pair to all parallel roots

A mixed displacement that vanishes on one disjoint pair vanishes
whenever the two matrix units multiply to zero in both orders.
The target roots may share a row or column, or even coincide.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LinearModel
open Matrix Subgroup BlockTest Steinberg Commuting
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {V : Type v} [AddCommGroup V] {G : Type w} [Group G] {i j k l : N}
variable {R : SpecialLinearGroup N K →* Ops V} {x y : SpecialLinearGroup N K}

omit [DecidableEq N] in
theorem spare (h : 7 ≤ Fintype.card N) (a b c d e f : N) :
    ∃ t, t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ t ≠ d ∧ t ≠ e ∧ t ≠ f := by
  classical
  have l : ({a,b,c,d,e,f} : Finset N).card < (Finset.univ : Finset N).card := by
    have u := Finset.card_insert_le a {b,c,d,e,f}
    have v := Finset.card_insert_le b {c,d,e,f}
    have w := Finset.card_insert_le c {d,e,f}
    have z := Finset.card_insert_le d {e,f}
    have m := Finset.card_insert_le e {f}
    rw [Finset.card_singleton] at m
    rw [Finset.card_univ]
    omega
  obtain ⟨t,_,p⟩ := Finset.exists_mem_notMem_of_card_lt_card l
  exact ⟨t,by simpa [not_or] using p⟩

def ParallelZero (R : SpecialLinearGroup N K →* Ops V) : Prop :=
  ∀ ⦃i j k l : N⦄ (ij : i ≠ j) (kl : k ≠ l), i ≠ l → j ≠ k →
    ∀ a b : K, Apart R (move K ij a) (move K kl b)

def MovingPairs (R : SpecialLinearGroup N K →* Ops V) : Prop :=
  ∀ ⦃i j k l : N⦄ (ij : i ≠ j) (kl : k ≠ l), i ≠ k → i ≠ l → j ≠ k → j ≠ l →
    ∀ ⦃a b : K⦄, a ≠ 0 → b ≠ 0 → ¬ Apart R (move K ij a) (move K kl b)

variable (h : 7 ≤ Fintype.card N)
include h

theorem change_first {ij : i ≠ j} {kl : k ≠ l} {a b : K} (ik : i ≠ k) (jl : j ≠ l)
    (nz : a ≠ 0) (s : Apart R (move K ij a) (move K kl b))
    {u v : N} (uv : u ≠ v) (ul : u ≠ l) (vk : v ≠ k) (c : K) :
    Apart R (move K uv c) (move K kl b) := by
  obtain ⟨t,ti,tj,tk,tl,tu,tv⟩ := spare h i j k l u v
  have m := s.left (parallel ti kl tl ik a⁻¹ b)
  rw [across tj,inv_mul_cancel₀ nz] at m
  have p : Apart R (move K tv 1) (move K kl b) := by
    by_cases e : j = v
    · subst v; exact m
    have d := m.right (parallel e kl jl vk 1 b)
    rwa [across tv,one_mul] at d
  have q := p.left (parallel tu.symm kl ul tk c b)
  rwa [across uv,mul_one] at q

theorem propagate {ij : i ≠ j} {kl : k ≠ l} {a b : K}
    (ik : i ≠ k) (jl : j ≠ l) (nz : a ≠ 0) (nb : b ≠ 0)
    (s : Apart R (move K ij a) (move K kl b)) : ParallelZero R := by
  intro x y u v xy uv xv yu c d
  obtain ⟨r,rk,rl,ru,rv,_,_⟩ := spare h k l u v k l
  obtain ⟨t,tk,tl,tu,tv,tr,_⟩ := spare h k l u v r r
  have q := change_first h ik jl nz s tr tl rk 1
  have g := change_first h tk.symm rl.symm nb (q.flip (parallel _ _ tl rk _ _))
    uv ru.symm tv.symm d
  exact change_first h tu rv one_ne_zero (g.flip (parallel _ _ ru.symm tv.symm _ _)) xy xv yu c

theorem moving (bad : ¬ ParallelZero R) : MovingPairs R := by
  intro i j k l ij kl ik _ _ jl a b na nb e
  exact bad (propagate h ik jl na nb e)

end QIso.Supplement.LinearModel
