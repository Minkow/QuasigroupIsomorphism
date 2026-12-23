import Quasigroup.BatchSliceKernel

/-! The fixed-base table enumerates a disjoint union of row products. Its size is a sum, even when different rows share coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchSlice
open Equiv Glue Glue.Active Glue.Active.System
universe u v w t r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I}
    {G : Type t} [Group G] {H : Type r} [Group H]
    {π : H →* G} {D : Extension K π} {B : Extension.Tests π J} {A : System K strip}
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 10500
variable [Fintype J] [∀ i, Finite (K i)]

def list (X : Type*) [Finite X] : List X :=
  letI := Fintype.ofFinite X
  Finset.univ.toList

theorem present {X : Type*} [Finite X] (x : X) : x ∈ list X := by
  unfold list
  simp

theorem size (X : Type*) [Finite X] : (list X).length = Nat.card X := by
  letI := Fintype.ofFinite X
  rw [list,Finset.length_toList,Finset.card_univ,Nat.card_eq_fintype_card]

open Finset
theorem volume (K : I → Type v) [∀ i, Finite (K i)]
    (strip : J → Finset I) :
    (list (Atom K strip)).length = ∑ j, ∏ i : ↥(strip j), Nat.card (K i.val) := by
  rw [size,Atom,Nat.card_sigma]
  apply sum_congr rfl
  intro j _
  rw [Tuple,Nat.card_pi]

omit [∀ i, Group (K i)] in
theorem length {a M : ℕ} (pos : 0 < M) (cap : ∀ i, Nat.card (K i) ≤ M)
    (arity : ∀ j, (strip j).card ≤ a) :
    (list (Atom K strip)).length ≤ Nat.card J * M^a := by
  rw [volume, Nat.card_eq_fintype_card]
  have b (j : J) : ∏ i : ↥(strip j), Nat.card (K i.val) ≤ M^a := by
    have f := prod_le_prod' (s := univ) (fun i _ => cap (i : ↥(strip j)).val)
    rw [prod_const,card_univ,Fintype.card_coe] at f
    exact f.trans (Nat.pow_le_pow_right pos (arity j))
  simpa only [sum_const,card_univ,smul_eq_mul] using
    (sum_le_sum (s := univ) (fun j _ => b j))

end QIso.BatchSlice

