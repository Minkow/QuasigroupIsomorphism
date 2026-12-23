import Quasigroup.BalancedScan
import Quasigroup.InducedFlag

/-! Interpret the integer tests over the prime field. Acceptance
is equivalent to both new dimensions being at most three quarters
of the old one. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CyclicScan
open Schreier Short Gluing Module
universe u v
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
  [DecidableEq V] (S : List G)

variable {T : Finset V}

def Closed.additive (h : Closed S T) : AddSubgroup V where
  carrier := ↑T
  zero_mem' := h.zero
  add_mem' := by
    intro x y hx hy
    simpa only [sub_sub_cancel,sub_zero,zero_sub,sub_neg_eq_add] using
      h.sub x hx _ (h.sub 0 h.zero y hy)
  neg_mem' := by intro x hx; simpa only [zero_sub] using h.sub 0 h.zero x hx

variable (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] [Fintype V]

def Closed.space (h : Closed S T) := (h.additive S).toZModSubmodule p

def Balanced (G : Type u) [Group G] [DistribMulAction G V] (U : Submodule (ZMod p) V) :=
  InvariantUnder G U.toAddSubgroup ∧
  4 * finrank (ZMod p) U ≤ 3 * finrank (ZMod p) V ∧
  4 * finrank (ZMod p) (V ⧸ U) ≤ 3 * finrank (ZMod p) V

omit [DecidableEq V] in
theorem sizes (U : Submodule (ZMod p) V) :
    (Fintype.card V ≤ (Nat.card U)^4 ∧ (Nat.card U)^4 ≤ (Fintype.card V)^3) ↔
    4 * finrank (ZMod p) U ≤ 3 * finrank (ZMod p) V ∧
    4 * finrank (ZMod p) (V ⧸ U) ≤ 3 * finrank (ZMod p) V := by
  letI : FiniteDimensional (ZMod p) V := Module.Finite.of_finite
  have r := U.finrank_quotient_add_finrank
  have pos : 1 < p := (Fact.out : p.Prime).one_lt
  rw [Module.card_eq_pow_finrank (K := ZMod p),Module.natCard_eq_pow_finrank (K := ZMod p),
    Nat.card_eq_fintype_card,ZMod.card,← pow_mul,← pow_mul,
    Nat.pow_le_pow_iff_right pos,Nat.pow_le_pow_iff_right pos]
  omega

omit [DecidableEq V] in
theorem dimension_of (h : Closed S T) (a : accept T) :
    Balanced p (groupOf S) (h.space S p) := by
  refine ⟨fun g => h.act _ g.property,(sizes p _).mp ?_⟩
  have t : Nat.card (h.space S p) = T.card :=
    (Nat.card_coe_set_eq (↑T : Set V)).trans (Set.ncard_coe_finset _)
  rw [t]
  exact a

omit [DecidableEq V] in
theorem to_list (U : Submodule (ZMod p) V) (ok : Balanced p (groupOf S) U) :
    ∃ T : Finset V, Closed S T ∧ accept T := by
  letI := Fintype.ofFinite ↥U
  let A := (U : Set V).toFinset
  have mem (x : V) : x ∈ A ↔ x ∈ U := Set.mem_toFinset
  refine ⟨A,⟨(mem _).mpr U.zero_mem,?_,?_⟩,?_⟩
  · intro x hx y hy
    exact (mem _).mpr (U.sub_mem ((mem _).mp hx) ((mem _).mp hy))
  · intro g hg x hx
    exact (mem _).mpr (ok.1 ⟨g,hg⟩ x ((mem _).mp hx))
  have e : A.card = Nat.card U := (Set.toFinset_card _).trans Nat.card_eq_fintype_card.symm
  unfold accept
  rw [e]
  exact (sizes p U).mpr ok.2

theorem success_iff {L : List V} (all : ∀ v, v ∈ L) :
    (split S L).isSome = true ↔ ∃ U : Submodule (ZMod p) V, Balanced p (groupOf S) U := by
  rw [← Option.ne_none_iff_isSome,ne_eq,complete S all,not_not]
  constructor
  · rintro ⟨T,h,a⟩
    exact ⟨_,dimension_of S p h a⟩
  rintro ⟨U,t⟩
  exact to_list S p U t

end QIso.CyclicScan
