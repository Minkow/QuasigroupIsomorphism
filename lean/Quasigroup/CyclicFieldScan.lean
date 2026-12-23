import Quasigroup.CyclicFieldGuard

/-! Filter a source-sized list of candidate graphs without expanding a rejected relation again. The output stores at most the square of the source size in pairs. -/
set_option autoImplicit false
namespace QIso.CyclicField
open CyclicScan Short Module
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    [DecidableEq X] [Fintype X] (S : List G) {x y : X}
set_option maxHeartbeats 540000

def scan (a : X) (U : List X) : List (Row X) :=
  U.filterMap fun b => (relation S a b).map (fun P => ⟨b,P⟩)

theorem scan_eq (a : X) (U : List X) : scan S a U = records S a U := by
  induction U with
  | nil => rfl
  | cons b U ih =>
    simp only [scan,records,List.filterMap_cons,List.map_cons,List.filter_cons,
      relation_eq,single,decide_eq_true_eq] at ih ⊢
    by_cases h : (pairs S a b).card ≤ Fintype.card X <;>
      simp only [h,↓reduceIte,Option.map_none,Option.map_some,ih]

theorem cost (a : X) (U : List X) :
    ((scan S a U).map fun r => r.points.card).sum ≤ U.length * Fintype.card X := by
  rw [scan_eq]
  calc
    _ ≤ (records S a U).length * Fintype.card X := by
      generalize h : records S a U = L
      have bound : ∀ r ∈ L, r.points.card ≤ Fintype.card X := by
        rw [←h]
        exact fun _ m => bounded S a m
      clear h
      induction L with
      | nil => simp
      | cons r L ih =>
        rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
        exact Nat.add_le_add (ih (fun y t => bound _ (List.mem_cons_of_mem _ t)))
          (bound _ List.mem_cons_self)
    _ ≤ _ := Nat.mul_le_mul_right _ (short S a U)
end QIso.CyclicField

