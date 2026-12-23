import Quasigroup.HyperbolicFailure

/-! The rank condition cannot be omitted, even with arbitrary finite fields. The witness acts on the remaining positive axis by a nontrivial square. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}
namespace Small
local notation "q" => quadraticShape K
local notation "a₀" => pos K (0 : Fin 2)
local notation "b₀" => neg K (0 : Fin 2)
local notation "a₁" => pos K (1 : Fin 2)
local notation "b₁" => neg K (1 : Fin 2)

theorem deletion_fails {c : K} (m : c ≠ 0) (t : c^2 ≠ 1) :
    ¬ (elementaryGroup q (Fin 2) ⊓ fixed [a₀,b₀] ≤ group q [a₀,b₀]) := by
  obtain ⟨d,e,a,b⟩ := torus m
  have f : Safe q (flip_one K) := twist_safe _ _
  let r := d * (flip_one K * d⁻¹ * (flip_one K)⁻¹)
  have h : r ∈ elementaryGroup q (Fin 2) :=
    (elementaryGroup q _).mul_mem e (f.normalize ((elementaryGroup q _).inv_mem e))
  have v := standard_two (K := K)
  have i : r ∈ fixed [a₀,b₀] :=
    two_iff.mpr ⟨torus_fix (safe e) a b v.ax v.ay,torus_fix (safe e) a b v.bx v.by'⟩
  intro bad
  have z : r ∈ group q [a₀,b₀] := bad ⟨h,i⟩
  rw [empty,Subgroup.mem_bot] at z
  have y : r a₁ = c^2 • a₁ := torus_action m a b
  rw [z] at y
  have w := congrArg (fun u => (q).form u b₁) y
  change (q).form a₁ b₁ = (q).form (c^2 • a₁) b₁ at w
  rw [scale,v.right.unit,mul_one] at w
  exact t w.symm

theorem exception [Finite K] (size : 3 < Nat.card K) :
    group q [a₀,b₀] < elementaryGroup q (Fin 2) ⊓ fixed [a₀,b₀] := by
  letI := Fintype.ofFinite K
  let S : Finset K := {0,1,-1}
  have n : S.card ≤ 3 := Finset.card_le_three
  have r : ∃ c : K, c ∉ S := by
    by_contra! h
    have m : Finset.univ ⊆ S := fun x _ => h x
    have u := Finset.card_le_card m
    rw [Finset.card_univ,← Nat.card_eq_fintype_card] at u
    omega
  obtain ⟨c,l⟩ := r
  simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at l
  have p : c^2 ≠ 1 := by
    intro h
    have y : (c-1)*(c+1) = 0 := by rw [mul_comm,←sq_sub_sq,h,one_pow,sub_self]
    exact (mul_eq_zero.mp y).elim (fun z => l.2.1 (sub_eq_zero.mp z))
      (fun z => l.2.2 (eq_neg_of_add_eq_zero_left z))
  exact lt_of_le_not_ge (by rw [empty]; exact bot_le) (deletion_fails l.1 p)

end Small

end QIso.Hyperbolic

