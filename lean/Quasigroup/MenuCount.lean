import Quasigroup.SingleChanges
import Mathlib.Data.Finite.Card

/-! Explicit numbers of simple positions and single-component
choices. These bounds are independent of the total number of lifts. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Subgroup Factors Diagonal Consistency
universe u v w t s r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I}

variable {G : Type t} [Group G] {H : Type s} [Group H]
    {π : H →* G} {D : Extension K π} {B : Extension.Tests π J} {A : System K strip}

namespace SimpleBuild
variable (F : SimpleBuild K) [Fintype I] [Nonempty J] (full : A.Full)



open Finset
variable {d n : ℕ}

omit [Fintype I] [Nonempty J] in
theorem small_block (bound : ∀ i, Nat.card (K i) ≤ 2^d) (i : I) :
    Fintype.card (F.inside i) ≤ d := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  refine le_trans ?_ (bound i)
  rw [Nat.card_congr (F.split i).toEquiv,Nat.card_pi]
  have h := prod_le_prod' (s := univ) (f := fun _ => 2) (g := fun j => Nat.card (F.T i j))
    (fun j _ => Finite.one_lt_card)
  simpa using h

omit [Nonempty J] in
theorem index_bound (bound : ∀ i, Nat.card (K i) ≤ 2^d) :
    Fintype.card F.Index ≤ Fintype.card I * d := by
  change Fintype.card (Σ i, F.inside i) ≤ _
  rw [Fintype.card_sigma]
  simpa using sum_le_sum (s := univ) fun i _ => F.small_block bound i

variable [∀ i, Finite (K i)]

omit [Fintype I] in
theorem option_bound (bound : ∀ i, Nat.card (K i) ≤ n) (q : F.Blocks full) :
    Nat.card ((F.network full 1).Options q) ≤ n := by
  have h := Nat.card_le_card_of_surjective _ (F.unpack_onto q.out)
  exact (Nat.card_le_card_of_injective (fun a : (F.network full 1).Options q => a.val)
    Subtype.val_injective).trans (h.trans (bound _))

theorem menu_count (bound : ∀ i, Nat.card (K i) ≤ n) :
    Nat.card (F.Menu full) ≤ Fintype.card F.Index * n := by
  let N := F.network full 1
  letI := Fintype.ofFinite N.Part
  have h : Fintype.card N.Part ≤ Fintype.card F.Index :=
    Fintype.card_le_of_surjective N.part Quotient.mk_surjective
  refine le_trans ?_ (Nat.mul_le_mul_right n h)
  rw [Menu,Nat.card_sigma]
  simpa only [sum_const,card_univ,smul_eq_mul] using
    sum_le_sum (s := univ) fun q _ => F.option_bound full bound q

end SimpleBuild
end QIso.Glue.Active
