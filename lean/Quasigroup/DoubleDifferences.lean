import Quasigroup.JoinWitness
import Quasigroup.LinearRemainder

/-! From one double-difference test and one shear witness per
component to an affine program on every restricted subquotient.
The number of orbit calls is at most the ambient dimension. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Moving
open Gluing Module
universe u v w i
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
  {V : Type v} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

variable {b : ℕ} {E : AddSubgroup V}
variable {H P : Subgroup G} {s : G}

variable {I : Type i} {U : I → Subgroup G} {a : I → G}

open Tensor Subgroup Short
variable [Finite V] [Finite G] {J : Type w} {L : J → Subgroup G}
    (join : H = iSup L) (q : ∀ j, Quasi (L j))
    (T : ∀ i, Marker p H (U i) (a i))
    (hit : ∀ j, ∃ t : L j, t ∉ center (L j) ∧ t.val ∈ iSup U)
    (two : ∀ i j, ∃ t : L j, t ∉ center (L j) ∧
      ∀ x : V, t.val • (a i • x-x) - (a i • x-x) = 0)
    (cost : p ≤ b) (cap : ∀ i, Nat.card (U i) ≤ b)
include join q T hit two cost cap

theorem double_flag :
    ∃ n ≤ finrank (ZMod p) V, Stages H b (⊥ : AddSubgroup V) ⊤ n :=
  linear_flag T (fun i => detects join q (T i).commutes (two i))
    (join_test join q (join_normal T) hit) cost cap

universe r
variable {M : Type r} [AddCommGroup M] [DistribMulAction H M]
    (R : Section H V M) (K : Subgroup H) (c : Patch K M) (v : M)
include R

def double_program :
    Σ n, { _d : c.Program v n b // n ≤ finrank (ZMod p) V} := by
  let h := double_flag join q T hit two cost cap
  exact ⟨h.choose,R.program K h.choose_spec.2 c v,h.choose_spec.1⟩

def double_solution (S : List K) (gen : groupOf S = ⊤) : c.Solution v :=
  (double_program join q T hit two cost cap R K c v).2.val.solve S gen

theorem double_length :
    (double_program join q T hit two cost cap R K c v).2.val.queries.length ≤ finrank (ZMod p) V := by
  let d := double_program join q T hit two cost cap R K c v
  exact d.2.val.length.le.trans d.2.property

theorem double_size (S : List K) (gen : groupOf S = ⊤) :
    (double_solution join q T hit two cost cap R K c v S gen).val.number ≤ Nat.log2 (Nat.card K) :=
  Patch.program_size _ (double_program join q T hit two cost cap R K c v).2.val
    _ (fun _ _ => decide_eq_true_iff) _ gen

end QIso.Moving
