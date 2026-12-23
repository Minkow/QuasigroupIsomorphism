import Quasigroup.FibreResidualSpan
import Quasigroup.FibreWindowWords

/-! Bound the size of the system by the number of roots times the same short-word bound. The estimate is uniform in the row system and the support radius. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreResidual
open Glue Glue.Active Gluing Equiv Short Schreier Finset Module
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

open Laws

open FibreWindow Elimination
variable [Fintype I] [Fintype J] [DecidableEq I] [∀ i, Finite (E i)]
    (L : Rows (ZMod p) E strip) (d : ℕ)

open Module

theorem count_forms {m : ℕ} (h : ∀ j, Nat.card (L.D j) ≤ m) (i : Index I d) :
    (forms L d i).length ≤ (Nat.card J*m+1)^(8*(1+d)) := by
  letI : ∀ j, Finite (L.D j) := fun j => Finite.of_surjective _ (L.legal j).mkQ_surjective
  letI := Finite.of_equiv _ (dualEquiv (ZMod p) (Space L.D)).toEquiv
  let R := listed L.boundary d i.val
  have e : (search L.boundary d i.val : Set (Labels (L := L))) = R := by
    ext l
    exact search_iff L.boundary d i.val l
  rw [forms,length_toList,←Set.ncard_coe_finset,e]
  have a : R ⊆ sparse (ZMod p) L.D (8*(1+d)) := fun _ h => h.1
  exact (Set.ncard_le_ncard a).trans (sparse_size (ZMod p) h _)

theorem count_system {m : ℕ} (h : ∀ j, Nat.card (L.D j) ≤ m) :
    (system L d).length ≤ Nat.card (Index I d)*((Nat.card J*m+1)^(8*(1+d))) := by
  let T := fun (i : Index I d) => (forms L d i).map (constraint L d i)
  have bound (s : List (Index I d)) :
      (s.flatMap T).length ≤ s.length*((Nat.card J*m+1)^(8*(1+d))) := by
    induction s with
    | nil => simp
    | cons i s ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,add_mul,one_mul,add_comm]
      apply Nat.add_le_add ih
      unfold T
      rw [List.length_map]
      exact count_forms L d h i
  have g := bound (univ : Finset (Index I d)).toList
  rw [length_toList,card_univ,←Nat.card_eq_fintype_card] at g
  exact g

end QIso.FibreResidual

