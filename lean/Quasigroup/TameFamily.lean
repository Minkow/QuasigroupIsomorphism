import Quasigroup.PrincipalCocycle
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! Commuting elements of order prime to p can be normalized
simultaneously. No multiplication of group orders is required. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch
open Moving Module
universe u v w i
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    {V : Type v} [AddCommGroup V] [DistribMulAction G V] (P : Patch G V)

open Subgroup
variable {I : Type i} {s : I → G}

omit [Fact p.Prime] in
theorem tame_order (comm : ∀ i j, Commute (s i) (s j))
    (ord : ∀ i, p.Coprime (orderOf (s i))) {x : G} (hx : x ∈ closure (Set.range s)) :
    ∃ n, p.Coprime n ∧ x^n = 1 := by
  have all : ∀ x ∈ Set.range s, ∀ y ∈ Set.range s, x*y=y*x := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact (comm i j).eq
  letI := closureCommGroupOfComm all
  induction hx using Subgroup.closure_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨_,ord i,pow_orderOf_eq_one _⟩
  | one => exact ⟨1,Nat.coprime_one_right _,one_pow _⟩
  | inv x _ ih =>
    obtain ⟨m,hm,h⟩ := ih
    exact ⟨m,hm,by rw [inv_pow,h,inv_one]⟩
  | mul x y hx hy a b =>
    have e : Commute x y :=
      congrArg Subtype.val (mul_comm (⟨x,hx⟩ : closure (Set.range s)) ⟨y,hy⟩)
    obtain ⟨m,hm,t⟩ := a
    obtain ⟨n,hn,u⟩ := b
    exact ⟨m*n,hm.mul_right hn,by
      rw [e.mul_pow,pow_mul,t,one_pow,one_mul,Nat.mul_comm,pow_mul,u,one_pow]⟩

theorem tame_closure [Finite G] (comm : ∀ i j, Commute (s i) (s j))
    (ord : ∀ i, p.Coprime (orderOf (s i))) : ¬ p ∣ Nat.card (closure (Set.range s)) := by
  intro h
  obtain ⟨x,e⟩ := exists_prime_orderOf_dvd_card' p h
  obtain ⟨n,k,t⟩ := tame_order comm ord x.property
  apply (Fact.out : p.Prime).coprime_iff_not_dvd.mp k
  rw [← e]
  exact orderOf_dvd_of_pow_eq_one (Subtype.ext t)

variable [vec : Module (ZMod p) V]
include vec

theorem normalize_family [Finite G] (comm : ∀ i j, Commute (s i) (s j))
    (ord : ∀ i, p.Coprime (orderOf (s i)))
    (rest : ∀ R : Patch G V, (∀ i, R.error (s i) = 0) → R.Principal) :
    P.Principal :=
  P.reduce_tame (tame_closure comm ord) (fun R h => rest R (fun i =>
    h (subset_closure (Set.mem_range_self i))))

end QIso.Gluing.Patch
