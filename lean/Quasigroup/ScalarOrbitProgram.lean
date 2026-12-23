import Quasigroup.ScalarOrbitPolar

/-! Compile exactly one bounded orbit query per scalar coordinate, with no query for linear equations or rigid comparisons. -/
set_option autoImplicit false
namespace QIso.ScalarOrbit
open Short Glue Schreier Flatten
universe u v w a b i j
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type w} [AddCommGroup Y] {n : ℕ}
open Flatten.Condition
variable (u : X ≃+ Y) (g : G)
variable [Fintype X] {member : G → List G → Bool}
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (a : State G)

def single (u : X ≃+ Y) (G : Type u) [Group G] [DistribMulAction G X] :
    Condition X Y → List (Query G)
  | .fail => []
  | .linear _ _ => []
  | @Condition.quad _ _ _ _ n p q r =>
    letI : NeZero n := ⟨p.ne'⟩
    [query q (r.pull u.toAddMonoidHom) G]

def tests (u : X ≃+ Y) (G : Type u) [Group G] [DistribMulAction G X]
    (L : List (Condition X Y)) := L.flatMap (single u G)

theorem single_size (G : Type u) [Group G] [DistribMulAction G X] (c : Condition X Y) :
    (single u G c).length ≤ 1 ∧ ∀ t ∈ single u G c, t.bound = Fintype.card X := by
  cases c <;> simp [single,query]

theorem test_size (G : Type u) [Group G] [DistribMulAction G X] (L : List (Condition X Y)) :
    (tests u G L).length ≤ L.length ∧ ∀ t ∈ tests u G L, t.bound = Fintype.card X := by
  constructor
  · induction L with
    | nil => exact le_rfl
    | cons c L ih =>
      rw [tests,List.flatMap_cons,List.length_append,List.length_cons,add_comm]
      exact Nat.add_le_add ih (single_size u G c).1
  intro t m
  obtain ⟨c,_,v⟩ := List.mem_flatMap.mp m
  exact (single_size u G c).2 t v

include ok in
theorem single_correct (c : Condition X Y)
    (inside : ∀ g, (reply a).denotes g → Coarse (move u g) c) (g : G) :
    (reply (run member a (single u G c))).denotes g ↔
      (reply a).denotes g ∧ Holds (move u g) c := by
  cases c with
  | fail | linear =>
    exact (and_iff_left_of_imp (inside g)).symm
  | @quad n p q r =>
    letI : NeZero n := ⟨p.ne'⟩
    rw [flatten_full]
    exact restrict _ _ ok a (fun x h => (flatten_coarse u x p q r).mp (inside x h)) g

end QIso.ScalarOrbit

