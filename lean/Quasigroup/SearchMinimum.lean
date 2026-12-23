import Quasigroup.SearchEnumeration
import Mathlib.Data.List.MinMax

/-! Choose a nonidentity element of the bounded quotient whose normal
closure is smallest. The score uses only lists on the source and a kernel test. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Search
open Subgroup Linear Cross
universe u v w r
variable {G : Type u} [Group G] {Q : Type v} [Group Q] {π : G →* Q}
    {B L U X Z : Subgroup G} {A R : Subgroup Q}
    {M : Type w} [AddCommGroup M] {ρ : Rep G M} {N a p b : ℕ}

open Short Schreier
variable {J : Type r} [Group J] {S T V : List J}

namespace Source
variable (s : Source J G b)

def conjugates (x : J) := NormalList.compute s.member s.gens [x] b

theorem normal_image [Finite J] {μ : J →* Q} (onto : Function.Surjective μ) (x : J) :
    (groupOf (s.conjugates x)).map μ = normalClosure {μ x} := by
  have e : {g : J | g ∈ [x]} = {x} := by ext; simp
  rw [conjugates,(NormalList.exact s.test s.all b s.room [x]).1,e,
    Subgroup.map_normalClosure _ μ onto,Set.image_singleton]

def score (test : J → Bool) (n : ℕ) (x : J) :=
  (tour test (s.conjugates x) n).length

def pick (test : J → Bool) (n : ℕ) (S : List J) :=
  ((nontrivialReps test S n).argmin (s.score test n)).getD 1

variable [Finite J] [Finite Q] {μ : J →* Q} (onto : Function.Surjective μ)
    {test : J → Bool} (ok : ∀ g, test g = true ↔ g ∈ μ.ker)
    {n : ℕ} (lim : Nat.card ((groupOf S).map μ) ≤ n)

omit [Finite J] in
include ok lim in
theorem represented {x : J} (m : x ∈ nontrivialReps test S n) :
    μ x ∈ (groupOf S).map μ ∧ μ x ≠ 1 :=
  (visits μ ok lim).mpr ⟨x,m,rfl⟩

include ok lim onto in
theorem score_eq [((groupOf S).map μ).Normal] {x : J}
    (m : x ∈ nontrivialReps test S n) :
    s.score test n x = Nat.card (normalClosure {μ x}) := by
  have le : normalClosure {μ x} ≤ (groupOf S).map μ :=
    normalClosure_le_normal (Set.singleton_subset_iff.mpr (represented ok lim m).1)
  have h : Nat.card ((groupOf (s.conjugates x)).map μ) ≤ n := by
    rw [s.normal_image onto]
    exact (Subgroup.card_le_of_le le).trans lim
  exact (enumeration_order μ ok h).trans (by rw [s.normal_image onto])

omit [Finite J] in
include ok lim in
theorem pick_mem (nz : (groupOf S).map μ ≠ ⊥) :
    s.pick test n S ∈ (nontrivialReps test S n).argmin (s.score test n) := by
  haveI := (Subgroup.nontrivial_iff_ne_bot _).mpr nz
  obtain ⟨q,ne⟩ := exists_ne (1 : (groupOf S).map μ)
  obtain ⟨x,m,_⟩ := (visits μ ok lim (q := q.val)).mp
    ⟨q.property,fun z => ne (Subtype.ext z)⟩
  unfold pick
  cases e : List.argmin (s.score test n) (nontrivialReps test S n) with
  | none => exact False.elim (List.not_mem_nil (List.argmin_eq_none.mp e ▸ m : x ∈ ([] : List J)))
  | some t => exact rfl

end Source

end QIso.Soluble.Search
