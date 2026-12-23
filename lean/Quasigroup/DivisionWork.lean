import Quasigroup.DivisionProof

/-! The common kernel has one subproblem per pair of a block
and a representative. There is one parent node per split. -/
set_option autoImplicit false
namespace QIso.Soluble
open Short Schreier Finset
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
open Glue
variable [DecidableEq X] {β n : ℕ} {P : X → G → Prop} {f : Routine G X}
    {S : List G} {U : List X}

theorem sum_list {Y : Type w} (A : List Y) (f : Y → ℕ) (c : ℕ)
    (h : ∀ y, f y ≤ c) : (A.map f).sum ≤ A.length*c := by
  induction A with
  | nil => simp
  | cons y A ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (A.length*c)]
    exact Nat.add_le_add (h y) ih

variable {B : Plan G X} (work : Works P β n f) (p : Sound β S U B)
    (sol : Bound S X β (n+1)) (size : U.toFinset.card ≤ n+1) (u : G)
include work p sol size

theorem divide_leaves : (divide f u B).leaves ≤ U.toFinset.card^(β+1) := by
  simp only [divide,gather,List.map_map]
  exact (sum_list B.reps _ (mass β B.parts)
    (fun t => (branch_result work p sol size u t).leaves)).trans p.price

theorem divide_nodes (pos : 0 < U.toFinset.card) :
    (divide f u B).nodes ≤ (n+1)*U.toFinset.card^(β+1) := by
  simp only [divide,gather,List.map_map]
  rw [Nat.succ_mul,Nat.add_comm (n*_)]
  refine Nat.add_le_add (pow_pos pos _) ?_
  refine (sum_list B.reps _ (n * mass β B.parts)
    (fun t => (branch_result work p sol size u t).nodes)).trans ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ p.price

end QIso.Soluble
