import Quasigroup.ClusterBatch

/-! Count the complete defect lists, retaining every character even on a mixed abelian domain. -/
set_option autoImplicit false
namespace QIso.Cluster
open Finset
universe u v w t s i j
attribute [local instance] QIso.Interpolate.homEq
variable {X : Type u} [AddCommGroup X] [Fintype X] {Y : Type v} [AddCommGroup Y] [DecidableEq Y]
  {A F : Finset (X →+ Y)} {R : ℕ}
open Median
variable [DecidableEq X] [Fintype Y] {xs : List X} {ys : List Y} {K p r : ℕ}
  {L : X →+ Y}
variable (t : Tight A p r R) (fx : ∀ x, x ∈ xs) (fy : ∀ y, y ∈ ys)
include t fx fy

omit t fx fy [Fintype Y] [DecidableEq X] in
theorem bundle {Z : Type t} [DecidableEq Z] (t : Tight A p r R)
    (S : Finset (X →+ Y) → Finset Z) (u : ∀ F ∈ parts A R, (S F).card ≤ K) :
    ((blocks A R).biUnion S).card ≤ p^r*K := by
  rw [blocks_eq]
  exact card_biUnion_le.trans ((sum_le_card_nsmul _ _ K u).trans
    (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ t.1.le))

omit fx fy in
theorem centers_bound (xs : List X) (ys : List Y) (K : ℕ) :
    (centers A R xs ys K).card < p^r := by
  apply card_image_le.trans_lt
  rw [blocks_eq]
  exact t.1

theorem batch_spec (m : F ∈ parts A R) :
    Names (table F xs ys (R^(4*r))) (middle F) :=
  table_spec (member m).1 (t.2 F m) fx fy

theorem outputs_bound :
    (outputs A R xs ys (R^(4*r))).card ≤ p^r*(R^(4*r))^4 := by
  refine bundle t _ (fun F m => ?_)
  obtain ⟨f,h⟩ := (member m).1
  rw [names_card (value_iff (batch_spec t fx fy m))]
  exact (vertical_bound _ f).trans ((left _ _).trans (center_near h (t.2 F m)))

theorem errors_bound :
    (errors A R xs ys (R^(4*r))).card ≤ p^r*(R^(4*r))^4 := by
  refine bundle t _ (fun F m => ?_)
  obtain ⟨f,h⟩ := (member m).1
  rw [tests_card fx (batch_spec t fx fy m)]
  exact (domain_bound _ f).trans ((right _ _).trans (center_near h (t.2 F m)))

end QIso.Cluster

