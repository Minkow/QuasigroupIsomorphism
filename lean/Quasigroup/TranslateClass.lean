import Quasigroup.EntropySize

/-! The covering inequality for an arbitrary nonempty subset.
One representative per occupied class suffices. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset
namespace QIso.Entropy
open Law
variable {Ω G : Type*} [Fintype Ω] [AddCommGroup G]

def doublingDeficit (X : Ω → G) :=
  logValues (minus X X) - Real.logb 2 (Fintype.card Ω)

theorem translate_class (X : Ω → G) (hx : Function.Injective X)
    (J : AddSubgroup G) (a : Ω) :
    Nat.card (Set.range (quotient J X)) * count (label X J) a ≤
      Nat.card (Set.range (minus X X)) := by
  let Z := quotient J X
  let rep (y : Set.range Z) : Ω := Classical.choose y.property
  have hr (y : Set.range Z) : Z (rep y) = y.val := Classical.choose_spec y.property
  let B := block (label X J) a
  let F (p : Set.range Z × ↥B) : Set.range (minus X X) :=
    ⟨X (rep p.1) - X p.2.val,(rep p.1,p.2.val),rfl⟩
  have hb (b : B) : Z a = Z b.val :=
    (quotient_eq J X _ _).mpr (mem_filter.mp b.property).2
  have hf : Function.Injective F := by
    rintro ⟨x,u⟩ ⟨y,v⟩ e
    have h : X (rep x) - X u.val = X (rep y) - X v.val := congrArg Subtype.val e
    have he : x = y := by
      apply Subtype.ext
      rw [← hr,← hr]
      have h₁ := congrArg (QuotientAddGroup.mk' J) h
      rw [map_sub,map_sub] at h₁
      change Z (rep x) - Z u.val = Z (rep y) - Z v.val at h₁
      rw [← hb,← hb] at h₁
      exact sub_left_injective h₁
    subst y
    exact Prod.ext rfl (Subtype.ext (hx (sub_right_injective h)))
  have h := Nat.card_le_card_of_injective F hf
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ↥B), Fintype.card_coe] at h
  exact h

theorem log_translate [Nonempty Ω] (X : Ω → G) (hx : Function.Injective X)
    (J : AddSubgroup G) :
    logValues (quotient J X) ≤
    (Law.uniform Ω).ent (quotient J X) + doublingDeficit X := by
  obtain ⟨a,ha,_,_⟩ := large_block (label X J) 1 (by decide)
  have p : (0:ℝ) < Nat.card (Set.range (quotient J X)) := Nat.cast_pos.mpr Nat.card_pos
  have q : (0:ℝ) < count (label X J) a := Nat.cast_pos.mpr (count_pos _ _)
  have h := translate_class X hx J a
  have h₁ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (mul_pos p q)
    (show (Nat.card (Set.range (quotient J X)):ℝ) * count (label X J) a ≤
      Nat.card (Set.range (minus X X)) by exact_mod_cast h)
  rw [Real.logb_mul p.ne' q.ne'] at h₁
  rw [uniform_ker,uniform_entropy,doublingDeficit,logValues,logValues]
  linarith [mean_bound (label X J) ha]

end QIso.Entropy
