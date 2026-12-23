import Quasigroup.FollowDriver

/-! Correctness and size of the outer search. The reference interpretation uses finite choice. The node estimate does not include the work of implementing its operations. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}

open Stack Geometry.ZScale

def tree (b : Setup α n z s) (t : Terminal P Q) (x : α) (a : ℕ) :=
  run (Node.program b t x (agenda P b x)) (fuel a n) .root

theorem outer (b : Setup α n z s) (t : Terminal P Q) (x : α) {a : ℕ} (large : s.a ≤ a) :
    (target P Q).Matches (combine (tree b t x a)) ∧
    ((tree b t x a).empty = true ↔ ¬ ∃ g, P.Iso Q g) ∧
    ((tree b t x a).nodes : ℝ) ≤ 2^((2*s.a+9)*s.d^2/s.z) :=
  solve_ok (Node.correct b t x (agenda P b x)) b.positive b.d_eq large

variable {ε : ℝ} {a : ℕ}

def setup (h : Ready n (exponent n ε)) (ambient : Fintype.card α ≤ n) (pays : coeff ≤ a) :=
  Setup.standard h ambient pays

def search (P Q : Table α) (x : α) (h : Ready n (exponent n ε))
    (ambient : Fintype.card α ≤ n) (pays : coeff ≤ a) :=
  tree (setup h ambient pays) (reference P Q) x a

theorem priced (h : Ready n (exponent n ε)) (ambient : Fintype.card α ≤ n)
    (pays : coeff ≤ a) (t : Terminal P Q) (x : α) (hp : 0 < ε) (he : ε ≤ 1/15)
    {w : ℝ} (nonneg : 0 ≤ w)
    (node : w ≤ (2:ℝ)^((a:ℝ)*(Real.logb 2 n)^2/(exponent n ε:ℝ))) :
    let T := tree (setup h ambient pays) t x a
    (target P Q).Matches (combine T) ∧
    (T.empty = true ↔ ¬ ∃ g, P.Iso Q g) ∧
    (T.nodes : ℝ)*w ≤ 2^((6*a+18)*(Real.logb 2 n)^((2:ℝ)-ε)) :=
  table_result h (Node.correct (setup h ambient pays) t x (agenda P _ x)) hp he nonneg node

theorem reference_result (P Q : Table α) (x : α) (h : Ready n (exponent n ε))
    (ambient : Fintype.card α ≤ n) (pays : coeff ≤ a) (hp : 0 < ε) (he : ε ≤ 1/15) :
    let T := search P Q x h ambient pays
    (target P Q).Matches (combine T) ∧
    (T.empty = true ↔ ¬ ∃ g, P.Iso Q g) ∧
    (T.nodes : ℝ) ≤ 2^((6*a+18)*(Real.logb 2 n)^((2:ℝ)-ε)) := by
  have ok := priced h ambient pays (reference P Q) x hp he (w := 1) zero_le_one
    (Real.one_le_rpow (by norm_num) (by positivity))
  simpa only [search,mul_one] using ok

end QIso.Follow

