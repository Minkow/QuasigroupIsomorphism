import Quasigroup.ShortList
import Mathlib.GroupTheory.PGroup

/-! The number of values needed to specify an additive character
is at most log to base p of the order of the p-group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Moving
open Short
universe u
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G]
  (hp : IsPGroup p G)
include hp

theorem increase {H K : Subgroup G} (h : H < K) :
    p*Nat.card H ≤ Nat.card K := by
  have strict := lt_of_not_ge fun c => h.ne (Subgroup.eq_of_le_of_card_ge h.le c)
  obtain ⟨i,a⟩ := IsPGroup.iff_card.mp (hp.to_subgroup H)
  obtain ⟨j,b⟩ := IsPGroup.iff_card.mp (hp.to_subgroup K)
  rw [a,b] at strict ⊢
  have t := (Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mp strict
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos t

theorem pshort {member : G → List G → Bool}
    (ok : ∀ g s, member g s = true ↔ g ∈ groupOf s) (s : List G) :
    p^(select member s).length ≤ Nat.card (groupOf (select member s)) := by
  induction s with
  | nil => exact Nat.card_pos
  | cons g s ih =>
    rw [select]
    split
    · exact ih
    rename_i h
    have fresh : g ∉ groupOf (select member s) := mt (ok g _).mpr h
    have t : groupOf (select member s) < groupOf (g :: select member s) := by
      refine lt_of_le_not_ge (by rw [extend]; exact le_sup_right) ?_
      exact fun le => fresh (le (Subgroup.subset_closure List.mem_cons_self))
    rw [List.length_cons,pow_succ']
    exact (Nat.mul_le_mul_left p ih).trans (increase hp t)

theorem p_generators : ∃ L : List G, groupOf L = ⊤ ∧ p^L.length ≤ Nat.card G := by
  letI := Fintype.ofFinite G
  let member := fun (g : G) (L : List G) => decide (g ∈ groupOf L)
  let S : List G := Finset.univ.toList
  have ok : ∀ g L, member g L = true ↔ g ∈ groupOf L := fun _ _ => decide_eq_true_iff
  have gen : groupOf (select member S) = ⊤ := by
    rw [generates ok]
    exact eq_top_iff.mpr (fun g _ => Subgroup.subset_closure (show g ∈ S by simp [S]))
  have t := pshort hp ok S
  rw [gen,Subgroup.card_top] at t
  exact ⟨_,gen,t⟩

end QIso.Moving
