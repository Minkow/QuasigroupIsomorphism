import Quasigroup.FollowRegisters
import Quasigroup.FollowExpense

/-! One schedule of comparisons at any reachable subtable. All ordinary extensions use the same system of auxiliary spaces. A bound on the cost of solving one such comparison is a separate obligation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Stack Carry Sweep
variable (b : Setup α n z s) (t : Terminal P Q)
namespace Node
variable (x : α) (schedule : Route n z (initial P x))
  {h : C.Proper s} {r : Route n z C} {V : View C Q}

def Priced (n z : ℕ) (s : Scale) (l : List Axis.{u})
    {I : Type v} {A : Finset H.Orbits} {B : Finset K.Orbits} {a : Ink α}
    (o : Sheet H K) (d : Guide H K A B a I) :=
  (d.measured o).value = d.extend o ∧
  (d.measured o).tries ≤ d.list.length*n ∧
  (d.measured o).log.length ≤ d.list.length*(n*(n+2))+2 ∧
  ∀ c ∈ (d.measured o).log,
    (Nat.card c.positions ≤ (n+n^2)^2 ∧ Nat.card c.target ≤ (n+n^2)^2) ∧
    Budget l (price n z) s.d c.input

theorem ordinary (seen : Seen (program b t x schedule) .root (.active h r V)) :
    ∃ l : List Axis.{u}, (l.length:ℝ) ≤ 2*s.z ∧ (dimensions l:ℝ) ≤ 2*s.d ∧
      (l.map (fun i => (i.dim:ℝ)*Real.logb 2 i.p)).sum ≤ 2*s.d ∧
      cells l+1 ≤ n^2+l.length ∧ Real.logb 2 (conductor l) ≤ 50*s.z^2 ∧
      ∀ {I : Type v} {A : Finset C.stage.Orbits} {B : Finset V.stage.Orbits} {a : Ink α}
        (d : Guide C.stage V.stage A B a I), Priced n z s l V.sheet d := by
  obtain ⟨l,u,o⟩ := persistent b t x schedule seen
  obtain ⟨w,f,i⟩ := u.total h.bounded
  refine ⟨l,f,(rank_bound l).trans w,(weighted l).trans_le w,
    positions l n b.positive (b.d_eq ▸ w),(distinct l).trans i,?_⟩
  intro I A B a d
  obtain ⟨y,j,q⟩ := d.comparisons V.sheet b.ambient
  exact ⟨d.measured_eq V.sheet,y,j,fun c e => ⟨q c e,d.groups V.sheet b o w c e⟩⟩

end Node

end QIso.Follow

