import Quasigroup.FollowGuide
import Quasigroup.CarryCertified

/-! Every intermediate record in an ordinary extension also inherits the original matrix witnesses. No bound on the size of a tuple is needed for the section cap. -/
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

def checkpoint := Names.walk o (paint o A B a) d.src d.dst r

theorem checkpoint_ink : (d.checkpoint o r).ink = paint o A B a := by
  cases r <;> rfl

theorem prior : (d.checkpoint o r).data.read.accepts ⊆ o.data.read.accepts :=
  fun _ u => Names.before o _ d.src d.dst r u

def blocks : Named H (d.checkpoint o r) where
  list := (r.map d.src).toFinset
  generates := rfl
  label i m := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    refine ⟨{x | K.index x = d.dst j},fun f h x v => ?_⟩
    have t := ((d.checkpoint o r).check f h).labels x v
    rw [d.checkpoint_ink] at t
    exact d.labels j x (f x) t.1.2 t.2

theorem cert {l : List Axis.{u}} (ambient : Fintype.card α ≤ n) (posk : 0 < k)
    (ok : Certified o l ((k:ℝ)*Real.logb 2 n)) :
    Certified (d.checkpoint o r) l ((k:ℝ)*Real.logb 2 n) :=
  ok.named ambient posk (d.prior o r) (d.blocks o r)

end Guide

end QIso.Follow

