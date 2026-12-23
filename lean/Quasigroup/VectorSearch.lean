import Quasigroup.BalancedDimension
import Quasigroup.PositionTour

/-! Enumerate vectors, compute each point stabilizer from the given
generators, and keep only the first successful binary split.
The group itself is never enumerated. -/
set_option autoImplicit false
namespace QIso.CyclicScan
open Schreier Short
universe u v
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
  [DecidableEq V] (S : List G)

variable [Fintype V]

def fixes (x : V) (g : G) : Bool := Position.fixes x g

def stabilizerList (x : V) := Position.generators S x

def task (L : List V) (x : V) := (split (stabilizerList S x) L).isSome

def first (L : List V) := L.find? (task S L)

def search (L : List V) : Option (V × Finset V) :=
  (first S L).bind fun x => (split (stabilizerList S x) L).map (fun U => (x,U))

omit [Fintype V] in
theorem fixes_ok (x : V) (g : G) : fixes x g = true ↔ g ∈ stabilizes x := Position.fixes_ok x g

omit [DecidableEq V] in
theorem small (x : V) : Small (groupOf S) (stabilizes x) (Fintype.card V) := by
  exact Position.small S x

theorem stabilizer_gen (x : V) :
    groupOf (stabilizerList S x) = groupOf S ⊓ stabilizes x :=
  Position.stab S x

theorem stabilizer_length (x : V) :
    (stabilizerList S x).length ≤ 2*S.length*Fintype.card V :=
  Position.gen_bound S x

theorem selected {L : List V} {x : V} {T : Finset V} (h : search S L = some (x,T)) :
    x ∈ L ∧ split (stabilizerList S x) L = some T := by
  unfold search at h
  cases e : first S L with
  | none => rw [e] at h; contradiction
  | some y =>
    rw [e] at h
    cases k : split (stabilizerList S y) L with
    | none => simp [k] at h
    | some A =>
      simp [k] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨List.mem_of_find?_eq_some e,k⟩

theorem found (L : List V) :
    (search S L).isSome = true ↔ ∃ x ∈ L, task S L x = true := by
  unfold search
  cases e : first S L with
  | none =>
    have n := List.find?_eq_none.mp e
    simp only [Option.bind_none,Option.isSome_none,Bool.false_eq_true,false_iff]
    rintro ⟨x,hx,k⟩
    exact n x hx k
  | some x =>
    have hit := List.find?_some e
    refine iff_of_true ?_ ⟨x,List.mem_of_find?_eq_some e,hit⟩
    simpa only [Option.bind_some,Option.isSome_map] using hit

variable (p : ℕ) [Fact p.Prime] [Module (ZMod p) V]

theorem search_iff {L : List V} (all : ∀ x, x ∈ L) :
    (search S L).isSome = true ↔
      ∃ (x : V) (U : Submodule (ZMod p) V), Balanced p ↥(groupOf S ⊓ stabilizes x) U := by
  rw [found]
  simp only [task,success_iff _ p all,all,true_and]
  refine exists_congr fun x => ?_
  rw [stabilizer_gen]

theorem result {L : List V} {x : V} {T : Finset V} (h : search S L = some (x,T)) :
    ∃ U : Submodule (ZMod p) V, (U : Set V) = T ∧
      Balanced p ↥(groupOf S ⊓ stabilizes x) U := by
  obtain ⟨c,a⟩ := sound _ (selected S h).2
  refine ⟨c.space _ p,rfl,?_⟩
  rw [← stabilizer_gen]
  exact dimension_of _ p c a

end QIso.CyclicScan
