import Quasigroup.FlattenChart

/-! Compare arbitrary formulas recursively in their given order. Mismatched arities, tags and constants fail. Each lower-level condition is extended to the same two ambient products. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Flatten
open Plot Finset Fourier.Predictor
universe u v w a b c i j
variable {s t s' t' : Shape.{u}} {B C : Block.{u}} {Z : Type v}
  {X : Type a} {Y : Type b} {U : Type c} {V : Type w}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup U] [AddCommGroup V]
  {m n k r : ℕ}
open Condition
open Shared (datum Data projector)

def list : {s : Shape.{u}} → Formula Z s → {t : Shape.{u}} → Formula Z t →
    List (Condition (Cell s) (Cell t))
  | _, .constant x, _, .constant y => guard (x = y)
  | _, .constant _, _, .branch _ _ _ => [fail]
  | _, .branch _ _ _, _, .constant _ => [fail]
  | _, @Formula.branch _ _ _ n K g A, _, @Formula.branch _ _ _ m L h D =>
    if j : n = m then
      keyList K L ++ concatenate fun i : Fin n =>
        branch (g i) (h (Fin.cast j i)) (list (A i) (D (Fin.cast j i)))
    else [fail]

theorem size (A : Formula Z s) (D : Formula Z t) :
    (list A D).length ≤ A.cost := by
  induction A generalizing t with
  | constant z =>
    cases D with
    | constant x => exact guard_length _
    | branch => exact le_rfl
  | @branch B s n K g A ih =>
    cases D with
    | constant x =>
      rw [list,Formula.cost,List.length_singleton]
      omega
    | @branch C t m L h D =>
      rw [list,Formula.cost]
      split
      · rename_i j
        subst m
        rw [List.length_append,concatenate_length]
        have b (i : Fin n) :
            (branch (g i) (h i) (list (A i) (D i))).length ≤ 1+(A i).cost := by
          rw [branch,List.length_cons,List.length_map,add_comm]
          exact Nat.add_le_add_left (ih i (D i)) _
        refine (Nat.add_le_add (key_size K L) (sum_le_sum (fun i _ => b i))).trans ?_
        rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
        omega
      · rw [List.length_singleton]
        omega

end QIso.Flatten

