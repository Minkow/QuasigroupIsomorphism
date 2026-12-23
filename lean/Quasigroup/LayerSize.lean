import Quasigroup.ChooseLayer
import Quasigroup.GroupRows

/-! Multiplicative accounting on the two children of a proper split. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Subgroup Socle Factors
universe u v w t a
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {R : Type t} {M : R → Type w} [∀ j, Group (M j)] {p : ℕ}

abbrev size (K : I → Type v) [∀ i, Group (K i)] := Nat.card (∀ i, K i)
abbrev upper (K : I → Type v) [∀ i, Group (K i)] (i : I) := K i ⧸ layer K i
abbrev lower (K : I → Type v) [∀ i, Group (K i)] (i : I) := ↥(layer K i)
abbrev π (K : I → Type v) [∀ i, Group (K i)] (i : I) : K i →* upper K i :=
  QuotientGroup.mk' (layer K i)
abbrev incl (K : I → Type v) [∀ i, Group (K i)] (i : I) : lower K i →* K i :=
  (layer K i).subtype

theorem ker (i : I) : (π K i).ker = selected (prime K) (K i) :=
  QuotientGroup.ker_mk' _

theorem representation : Function.Surjective (product (π K)) :=
  product_surj fun _ => QuotientGroup.mk'_surjective _

def entire (K : I → Type v) [∀ i, Group (K i)] := ∀ i, layer K i = ⊤

theorem true_upper (h : ¬entire K) : Nontrivial (∀ i, upper K i) := by
  by_contra! tr
  apply h
  intro i
  apply top_unique
  intro x _
  have e := congrFun (Subsingleton.elim (product (π K) (Pi.mulSingle i x)) 1) i
  change π K i (Pi.mulSingle i x i) = 1 at e
  rw [Pi.mulSingle_eq_same] at e
  have m := MonoidHom.mem_ker.mpr e
  rwa [show (π K i).ker = layer K i from ker i] at m

variable [Finite I] [∀ i, Finite (K i)]

omit [∀ i, Finite (K i)] in
theorem size_split : size K = size (upper K) * size (lower K) := by
  letI := Fintype.ofFinite I
  unfold size
  rw [Nat.card_pi,Nat.card_pi,Nat.card_pi,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (layer K i).card_eq_card_quotient_mul_card_subgroup

theorem true_lower (h : 1 < size K) : 1 < size (lower K) := by
  letI := Finite.one_lt_card_iff_nontrivial.mp h
  obtain ⟨i,hi⟩ := active_slot (K := K)
  letI : Nontrivial (lower K i) := (layer K i).nontrivial_iff_ne_bot.mpr hi
  letI : Nontrivial (∀ i, lower K i) := (Pi.mulSingle_injective (M := lower K) i).nontrivial
  exact Finite.one_lt_card

theorem children (h : 1 < size K) (proper : ¬entire K) :
    (1 < size (upper K) ∧ size (upper K) < size K) ∧
    (1 < size (lower K) ∧ size (lower K) < size K) := by
  have left := Finite.one_lt_card_iff_nontrivial.mpr (true_upper proper)
  have right := true_lower h
  refine ⟨⟨left,?_⟩,right,?_⟩
  · rw [size_split (K := K)]
    exact lt_mul_of_one_lt_right Nat.card_pos right
  rw [size_split (K := K)]
  exact lt_mul_of_one_lt_left Nat.card_pos left

def simple_product (h : entire K) (none : prime K = 0) (i : I) :
    K i ≃* (∀ j : Coordinate (socle (K i)), j.Factor) :=
  topEquiv.symm.trans ((MulEquiv.subgroupCongr (h i).symm).trans (factors none i))

omit [Finite I] [∀ i, Finite (K i)] in
theorem vector (full : entire K) (nz : prime K ≠ 0) :
    (prime K).Prime ∧ ∀ i, (∀ x y : K i, Commute x y) ∧ (∀ x : K i, x ^ prime K = 1) := by
  obtain ⟨hp,all⟩ := elementary nz
  exact ⟨hp,fun i => ⟨fun x y => (all i).1 x (by rw [full]; trivial) y (by rw [full]; trivial),
    fun x => (all i).2 x (by rw [full]; trivial)⟩⟩

end QIso.Glue.Active
