import Quasigroup.ScalarOrbitProgram

/-! Sequential lifting on a single surviving coset. Passing an earlier register never requires retesting a later polarization, and the orbit bound is charged once per register. -/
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

variable (L : List (Condition X Y))
include ok

theorem run_correct (inside : ∀ g, (reply a).denotes g → Loose (move u g) L) (g : G) :
    (reply (run member a (tests u G L))).denotes g ↔
      (reply a).denotes g ∧ Meets (move u g) L := by
  induction L generalizing a with
  | nil => simp [tests,run,Meets]
  | cons c L ih =>
    have t := single_correct u ok a c (fun g h => inside g h c List.mem_cons_self)
    have w : tests u G (c::L) = single u G c ++ tests u G L := List.flatMap_cons
    rw [w,show run member a (single u G c ++ tests u G L) =
      run member (run member a (single u G c)) (tests u G L) from List.foldl_append]
    rw [ih (run member a (single u G c)) (fun x h d m =>
      inside x ((t x).mp h).1 d (List.mem_cons_of_mem _ m)),t,meet_cons,and_assoc]

theorem result (solved : (reply a).Correct (fun g => Loose (move u g) L)) :
    (reply (run member a (tests u G L))).Correct (fun g => Meets (move u g) L) := by
  intro g
  rw [run_correct u ok a L (fun x => (solved x).mpr),← solved]
  exact (and_iff_right_of_imp (relax _ _)).symm

theorem restrict_result {P : G → Prop}
    (solved : (reply a).Correct (fun g => P g ∧ Loose (move u g) L)) :
    (reply (run member a (tests u G L))).Correct (fun g => P g ∧ Meets (move u g) L) := by
  intro g
  rw [run_correct u ok a L (fun x h => ((solved x).mpr h).2),← solved,and_assoc]
  exact and_congr_right (fun _ => (and_iff_right_of_imp (relax _ _)).symm)

end QIso.ScalarOrbit

