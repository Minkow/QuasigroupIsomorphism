import Quasigroup.FollowMeasured
import Quasigroup.CarryDispatch

/-! A uniform bound for all group inputs in the logged computation. The number of retained axes and the order bound stay tied to the original path even during a list of internal root extensions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Sweep
variable {I : Type v} {A : Finset H.Orbits} {B : Finset K.Orbits} {a : Ink α}
namespace Guide
open Carry
variable (d : Guide H K A B a I) (o : Sheet H K) (r : List I)
variable {l : List Axis.{u}} (b : Setup α n z s)
  (ok : Certified o l (((z^6:ℕ):ℝ)*Real.logb 2 n)) (room : volume l ≤ 2*s.d)

include b ok

theorem previous :
    Certified (Names.measured o (paint o A B a) d.src d.dst r).value l
      (((z^6:ℕ):ℝ)*Real.logb 2 n) := by
  rw [Names.measured_eq]
  exact d.cert o r b.ambient (pow_pos b.ready.largeZ.pos _) ok

include room
theorem interim : ∀ c ∈ (Names.measured o (paint o A B a) d.src d.dst r).log,
    Budget l (((z^6:ℕ):ℝ)*Real.logb 2 n) s.d c.input := by
  induction r with
  | nil =>
    exact Carry.inspect ok room (Agenda.level_bound H b.upper) (Names.portion K d.dst [])
      (paint o A B a)
  | cons i r ih =>
    intro c e
    rw [Names.measured] at e
    rcases List.mem_append.mp e with v|v
    · exact ih _ v
    exact Carry.billed (d.previous o r b ok) room (Agenda.level_bound _ b.upper)
      (Names.point H d.src i) (H' := Names.portion H d.src (i::r))
      (Names.inserting H d.src r i (Names.point_in H d.src i))
      (Names.portion K d.dst (i::r)) (paint o A B a) _ v

theorem groups : ∀ c ∈ (d.measured o).log,
    Budget l (((z^6:ℕ):ℝ)*Real.logb 2 n) s.d c.input := by
  intro c e
  rcases List.mem_append.mp e with v|v
  · exact d.interim o _ b ok room _ v
  exact Carry.inspect (d.previous o _ b ok) room (Agenda.level_bound _ b.upper)
    (expand K B) (paint o A B a) _ v

end Guide

end QIso.Follow

