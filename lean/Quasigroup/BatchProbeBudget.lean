import Quasigroup.BatchProbeBelow

/-! Sum the complete lists of original predicates behind a fixed-parameter scan. The sum is taken over the actual disjoint union used to build the cache. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchProbe
open Glue Glue.Active Glue.Family Finset
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 15200
variable {X : Type u} {M : ℕ} (s : C.Split) (j : V.Strip a)
variable (p : Plan C X M)

def calls (g : C.H) (u : BatchSlice.allRows C) : List X :=
  p.keys (BatchSlice.label C.D g u) u.1

def amount (g : C.H) :=
  ((BatchSlice.list (BatchSlice.allRows C)).flatMap (calls p g)).length

theorem one (g : C.H) [Fintype (Row C j)] :
    (∑ x : Row C j, (calls p g ⟨j,x⟩).length) ≤ M := by
  have t := squeeze (BatchSlice.list (Row C j)) (fun x => calls p g ⟨j,x⟩) 1
    (M := M) (fun x => by rw [one_mul,BatchSlice.size]; exact p.limit _ _)
  rw [Nat.mul_one,List.length_flatMap,BatchSlice.list] at t
  have e : Fintype.ofFinite (Row C j) = ‹Fintype (Row C j)› := Subsingleton.elim _ _
  simp only [e,Finset.sum_map_toList] at t
  exact t

theorem bound (g : C.H) : amount p g ≤ Nat.card (V.Strip a)*M := by
  letI : ∀ j : V.Strip a, Fintype (Row C j) := fun _ => Fintype.ofFinite _
  have e : Fintype.ofFinite (BatchSlice.allRows C) =
      (inferInstance : Fintype (Σ j : V.Strip a, Row C j)) := Subsingleton.elim _ _
  rw [amount,List.length_flatMap,BatchSlice.list]
  simp only [e,Finset.sum_map_toList]
  rw [Fintype.sum_sigma]
  exact (sum_le_sum (fun j _ => one j p g)).trans_eq
    (by rw [sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card])

end QIso.BatchProbe

