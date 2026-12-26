import Supplement.Index.Classical
import Supplement.Index.LineDegree
import Supplement.Index.LowCost
import Supplement.Primitive.Inner

/-!
# The order estimate for every simple linear image

At high dimension one gets the full automorphism bound in degree
at least 25. At low dimension we retain the actual almost simple
group acting on X, as needed at the smallest degrees.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Module Subgroup Recognition Realization ProjectiveLine
universe u v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {X : Type v}
open Primitive Factors Outer
variable [Finite K] [Finite V] [Finite X]

theorem low_bits (hi : finrank K V ≤ 4)
    (h : 2 < finrank K V ∨ finrank K V = 2 ∧ 3 < Nat.card K)
    (π : LinearQuotient K V →* Equiv.Perm X) (k : Function.Injective π) :
    bits (LinearAut K V) ≤ 5+4*lg (Nat.card X) ∨
      3*bits (LinearAut K V) ≤ 3+16*lg (Nat.card X) := by
  letI := Implementer.finiteLinear K V
  letI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
  rcases h with d|⟨d,q⟩
  · obtain ⟨p,hp⟩ := CharP.exists K
    letI := hp
    letI := Fintype.ofFinite K
    obtain ⟨_,prime,_⟩ := FiniteField.card K p
    letI : Fact p.Prime := ⟨prime⟩
    exact Or.inr (short_log Finite.one_lt_card d hi (Linear.projective_lower d π k)
      (linear_order _ (ordinary_realizations p d)) Nat.card_pos)
  have r := linear_order (Special K V) (fun a => Or.inl (ProjectiveLine.direct d q a))
  rw [d] at r
  exact Or.inl (line_log Finite.one_lt_card (line_lower d q π k) r Nat.card_pos)

end QIso.Supplement.Index

namespace QIso.Supplement
open Module Primitive Factors
universe v

theorem SLImage.order {T X : Type v} [Group T] [Finite T] [IsSimpleGroup T] [Finite X]
    (l : SLImage T) (na : Diagonal.Nonabelian T)
    (J : Subgroup (MulAut T)) (h : ContainsInner J)
    (ρ : J →* Equiv.Perm X) (k : Function.Injective ρ) :
    ComponentCost (Nat.card X) (bits J) := by
  let r := ρ.comp (Primitive.inside h)
  have i : Function.Injective r := k.comp (inside_injective h na)
  have lower : bits J ≤ bits (MulAut T) := monotone Nat.card_pos J.card_le_card_group
  obtain ⟨F,_,_,m,f,s⟩ := l
  by_cases high : 5 ≤ m
  · have a : LinearImage T := ⟨F,inferInstance,inferInstance,m,high,f,s⟩
    obtain ⟨d,t⟩ := a.order na r i
    exact ⟨fun _ => lower.trans t,fun n => False.elim (by omega)⟩
  apply Index.small_cost (degree na r i) (Index.at_most_six ρ k)
  obtain ⟨dim,⟨e⟩⟩ := SL.projective na f s
  have b : finrank F (Fin m → F) = m := by rw [finrank_pi,Fintype.card_fin]
  have u := Index.low_bits (show finrank F (Fin m → F) ≤ 4 by omega)
    (by rw [b]; exact dim) (r.comp e.symm.toMonoidHom) (i.comp e.symm.injective)
  have p : bits J ≤ bits (Realization.LinearAut F (Fin m → F)) := by
    unfold bits at lower ⊢
    rw [Nat.card_congr (MulAut.congr e).toEquiv] at lower
    exact lower
  rcases u with t|t
  · exact Or.inl (p.trans t)
  exact Or.inr ((mul_le_mul_of_nonneg_left p (by norm_num : (0:ℝ) ≤ 3)).trans t)

end QIso.Supplement
