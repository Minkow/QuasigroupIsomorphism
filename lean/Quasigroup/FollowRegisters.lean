import Quasigroup.FollowUniform
import Quasigroup.CarryPrimes
import Quasigroup.CarryProduct

/-! A path-uniform matrix representation for each stored group. Distinct primes, true dimensions, generator length, kernel sections and explicit positions all have separate bounds. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Stack
variable (b : Setup α n z s) (t : Terminal P Q)
namespace Node
variable (x : α) (schedule : Route n z (initial P x))
open Carry

open Factors
variable {h : C.Proper s} {r : Route n z C} {V : View C Q}

theorem registers (seen : Seen (program b t x schedule) .root (.active h r V))
    (a : Hit V.sheet) :
    ∃ (l : List Axis.{u}) (D : Cover a.group (space l).T),
      Function.Surjective D.point ∧
      a.L.length ≤ (n.log2+1)*(n.log2+2) ∧
      bits D.joint ≤ 5*s.d^2+s.d ∧
      cells l + 1 ≤ n^2 + l.length ∧
      (l.length:ℝ) ≤ 2*s.z ∧
      Real.logb 2 (conductor l) ≤ 50*s.z^2 ∧
      (dimensions l:ℝ) ≤ 2*s.d ∧
      (l.map (fun i => (i.dim:ℝ)*Real.logb 2 i.p)).sum ≤ 2*s.d ∧
      (display l D).ker = D.matrices.ker ∧ Cap (display l D).ker (price n z) := by
  obtain ⟨p⟩ := uniform b t x schedule seen a
  have u := ((card_le_univ C.stage.S).trans b.ambient).trans Nat.lt_log2_self.le
  refine ⟨p.axes,p.D,p.D.onto,V.sheet.size a.record u,p.order,p.explicit,p.amount,
    (distinct p.axes).trans p.primes,(rank_bound p.axes).trans p.volume,
    (weighted p.axes).trans_le p.volume,display_ker _ _,?_⟩
  rw [display_ker]
  exact p.kernel

end Node

end QIso.Follow

