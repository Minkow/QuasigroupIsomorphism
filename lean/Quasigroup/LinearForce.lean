import Quasigroup.RowPlan
import Quasigroup.DetectedInvariant

/-! The local row kernels only need to retain the forcing implications
from the original lists. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Finset Gluing Module Submodule
universe u v w
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {a h : ℕ}
    {k : Type v} [Field k] {E : V.Names → Type w} [∀ i, AddCommGroup (E i)]
    [∀ i, Module k (E i)]

abbrev Equations (V : Family P) (a : ℕ) (k : Type v) [Field k]
    (E : V.Names → Type w) [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)] :=
  Rows k E (fun j : V.Strip a => j.val)

variable (L : V.Equations a k E) {G Z : Finset V.Names}

def Retained := ∀ j : V.Strip a, ∀ i ∈ j.val, V.implies (j.val.erase i) i → L.Determines j i

def Plan.linear (F : V.Plan a G Z) (r : Retained L) : Forcing L.boundary (V.missed G Z) a where
  row := fun j => j.val
  root := F.row
  arity := fun j => j.property.2
  localizes := fun j _ h => L.absent j h
  unique := fun v hv => L.injective (F.contains v hv)
    (r _ _ (F.contains v hv) (F.fixes v hv))
  only_bad := fun i hi j hj ne t => (mem_sdiff.mp hj).2 (F.other i hi j t ne)

structure Lift (L : V.Equations a k E) where
  map : Space E →ₗ[k] Space E
  p : V.Names → V.Names
  q : V.Strip a → V.Strip a
  single : BlockMap map p
  ok : L.compatible map q

namespace Lift
variable {L} (s : Lift L)
abbrev induce := L.move s.map s.q

theorem motion : Motion L.boundary s.map s.induce s.p s.q :=
  ⟨s.single,L.moving _ _,L.intertwine _ _ s.ok⟩

end Lift

variable {L} (s t u : Lift L)

def Plan.test (F : V.Plan a G Z) (few : Z.card ≤ a) (r : Retained L)
    (good : ∀ x i, i ∈ insert V.zero G → triple s.map t.map u.map x i = 0) :
    Gluing.Test L.boundary a where
  good := insert V.zero G
  extra := Z
  bad := V.missed G Z
  few := few
  covers := V.away G Z
  force := F.linear L r
  f := s.map
  g := t.map
  h := u.map
  f' := s.induce
  g' := t.induce
  h' := u.induce
  p := s.p
  q := t.p
  r := u.p
  p' := s.q
  q' := t.q
  r' := u.q
  move1 := s.single
  move2 := t.single
  move3 := u.single
  move1' := s.motion.second
  move2' := t.motion.second
  move3' := u.motion.second
  intertwine1 := s.motion.rel
  intertwine2 := t.motion.rel
  intertwine3 := u.motion.rel
  good_zero := good

theorem residual [DecidableEq α] (r : Retained L)
    (valid : G ⊆ V.active) (cover : 2^h * (V.points G).card ≥ Fintype.card α)
    (room : h+3 ≤ a) (good : ∀ x i, i ∈ insert V.zero G → triple s.map t.map u.map x i = 0)
    {m : Space L.D} (hm : m ∈ (Gluing.Z L.boundary a).dualCoannihilator) :
    (LinearMap.range L.boundary).mkQ (triple s.induce t.induce u.induce m) = 0 := by
  obtain ⟨Z,_,size,⟨F⟩⟩ := V.plan valid cover room
  have few : Z.card ≤ a := by omega
  exact (F.test s t u few r good).residual_zero hm

end QIso.Glue.Family
