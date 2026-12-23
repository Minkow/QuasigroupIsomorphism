import Quasigroup.BalancedDimension

/-! The same enumeration detects any proper nonzero invariant space,
for the free splits of a tensor factor. -/
set_option autoImplicit false
namespace QIso.CyclicScan
open Schreier Short
universe u v
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
  [DecidableEq V] (S : List G)

variable [Fintype V]

def good (x : V) := decide (x ≠ 0 ∧ (cyclic S x).card < Fintype.card V)
def proper (L : List V) := L.find? (good S)

variable (p : ℕ) [Fact p.Prime] [Module (ZMod p) V]
open Gluing Module

def Reducible (G : Type u) [Group G] (p : ℕ) [Fact p.Prime] (V : Type v)
    [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V] :=
  ∃ U : Submodule (ZMod p) V, InvariantUnder G U.toAddSubgroup ∧ U ≠ ⊥ ∧ U ≠ ⊤

theorem proper_space {L : List V} {x : V} (ok : proper S L = some x) :
    let U := (closed S x).space S p
    InvariantUnder (groupOf S) U.toAddSubgroup ∧ U ≠ ⊥ ∧ U ≠ ⊤ := by
  have t := List.find?_some ok
  rw [good,decide_eq_true_eq] at t
  let U := (closed S x).space S p
  refine ⟨fun g => (closed S x).act _ g.property,?_,?_⟩
  · intro h
    have hx : x ∈ U := self S x
    change U = ⊥ at h
    rw [h,Submodule.mem_bot] at hx
    exact t.1 hx
  intro h
  have e : cyclic S x = Finset.univ := by
    ext y
    change y ∈ U ↔ _
    change U = ⊤ at h
    rw [h]
    exact iff_of_true Submodule.mem_top (Finset.mem_univ _)
  exact t.2.ne (by rw [e,Finset.card_univ])

theorem reducible_iff {L : List V} (all : ∀ v, v ∈ L) :
    (proper S L).isSome = true ↔ Reducible (groupOf S) p V := by
  constructor
  · intro ok
    obtain ⟨x,h⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨_,proper_space S p h⟩
  rintro ⟨U,inv,lo,hi⟩
  obtain ⟨x,hx,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot lo
  have sub : ∀ y ∈ cyclic S x, y ∈ U := by
    classical
    letI := Fintype.ofFinite ↥U
    let A := (U : Set V).toFinset
    have mem (y : V) : y ∈ A ↔ y ∈ U := Set.mem_toFinset
    have c : Closed S A := by
      refine ⟨(mem _).mpr U.zero_mem,?_,?_⟩
      · intro a ha b hb
        exact (mem _).mpr (U.sub_mem ((mem _).mp ha) ((mem _).mp hb))
      intro g hg y hy
      exact (mem _).mpr (inv ⟨g,hg⟩ _ ((mem _).mp hy))
    exact fun y hy => (mem _).mp (smallest S c ((mem _).mpr hx) hy)
  have h : cyclic S x ≠ Finset.univ := fun e => hi (eq_top_iff.mpr
    (fun y _ => sub y (e.symm ▸ Finset.mem_univ _)))
  have lt := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,h⟩)
  rw [Finset.card_univ] at lt
  rw [← Option.ne_none_iff_isSome]
  exact fun e => List.find?_eq_none.mp e x (all x) (decide_eq_true ⟨ne,lt⟩)

end QIso.CyclicScan
