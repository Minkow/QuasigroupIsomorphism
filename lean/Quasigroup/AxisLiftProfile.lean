import Quasigroup.AxisLiftEncoded
import Quasigroup.OutlineWitness

/-! For a prescribed visible map only the flag, tie and position constraints remain. One pair color includes the full column of incidences with the old points. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisLift
open Carry Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
variable {ε : ℝ}
open Shifts
variable (a : Axis.{u})
set_option maxHeartbeats 2500000
open Geometry Outline Follow
variable {P : Table α} (A : Profile P a.V)

def stamp (e : Perm α) (v : a.V × a.V) : Prop × Prop × Set α :=
  (A.flag v.1,A.tie v.1 v.2,{x | v.1 ∈ A.pos (e x)})

def profile (e : Perm α) : Probe a.V :=
  Probe.number (stamp a A 1) (stamp a A e)

theorem profile_iff (e : Perm α) (prod : P.Iso P e)
    (base : ∀ x, x ∈ A.H.S ↔ e x ∈ A.H.S) (g : AddAut a.V) :
    (profile a A e).test g ↔ Actual A A e g := by
  rw [profile,Probe.number_iff]
  constructor
  · intro h
    refine ⟨prod,base,?_,?_,?_⟩
    · intro v
      exact Iff.of_eq (Prod.mk.inj (h v v)).1
    · intro v t
      exact Iff.of_eq (Prod.mk.inj (Prod.mk.inj (h v t)).2).1
    intro x v
    exact Set.ext_iff.mp (Prod.mk.inj (Prod.mk.inj (h v v)).2).2 x
  intro h v t
  exact Prod.ext (propext (h.flag v)) (Prod.ext (propext (h.tie v t))
    (Set.ext (fun x => h.pos x v)))

variable {A} {β δ W : Type u} [Add W] {Q : Table β} {B : Profile Q W}
    {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
    (p : Place A H H') (t : Place B K K') {v : Sheet H' K'} (y : Hit v)

theorem witness (h : p.Proved t v) : Single a (p.witness t y h) := by
  refine ⟨fun g => profile a A (p.domain y g),fun g k => ?_⟩
  obtain ⟨u,m⟩ := p.witnesses t y h g
  have z : Actual A A (p.domain y g) u := m
  exact (profile_iff a A _ z.prod z.base k).symm

end QIso.AxisLift

