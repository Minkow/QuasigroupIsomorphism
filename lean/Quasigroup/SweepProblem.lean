import Quasigroup.SweepSolve

/-! Specify a local extension by its two visible tables, accumulated point constraints and one supported condition. A proposed answer must describe exactly the normalized restrictions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}
open Grow
variable {α : Type u} [Fintype α] {A B : Set α}
  {P Q : Table α} {f : Perm α}
open Geometry Follow
variable {S T : Finset α} {H : Stage P} {K : Stage Q}
variable {H' : Stage P} {K' : Stage Q} {o : Sheet H K}

namespace Problem
variable (D : Problem H K)

def Exact (v : State (Perm α)) := (reply v).Correct (· ∈ D.target.accepts)

omit [Fintype α] in
theorem shape (f : Perm α) :
    f ∈ D.target.accepts ↔
      (f ∈ D.need.accepts ∧ Rows H K D.ink f) ∧
        ∀ x ∉ H.S, f x = anchor H.S K.S x :=
  ⟨fun h => ⟨h.1,fun x i => h.2 ⟨x,i⟩⟩,fun h => ⟨h.1,fun x => h.2 _ x.property⟩⟩

variable {v : State (Perm α)} (q : D.Exact v)

include q in
theorem valid : Represents D.target.accepts (Soluble.shrink Run.member v) :=
  denotes_iff.mpr fun f => (q f).trans (Soluble.shrink_eq Run.member_ok v f).symm

include q in
theorem read (f : Perm α) :
    Reads H.S (Soluble.shrink Run.member v) f ↔ f ∈ D.rule.accepts :=
  Pack.decode _ (D.inside.meet (rows_on H K D.ink)) (T := K.S)
    (fun _ h => (show Rows H K D.ink _ from h.2).carries) (D.valid q) f

theorem small (v : State (Perm α)) : Tiny (Soluble.shrink Run.member v) := by
  cases v with
  | none => simp [Soluble.shrink,Tiny]
  | some b =>
    intro a h
    obtain rfl := Option.mem_some_iff.mp h
    exact Short.short Run.member_ok _

def install (v : State (Perm α)) (h : D.Exact v) : Sheet H K where
  ink := D.ink
  data := {
    out := Soluble.shrink Run.member v
    short := small _
    tight := by
      intro f g a b x i
      have t := D.valid h
      have k : f x = anchor H.S K.S x := ((t _).mpr a).2 ⟨x,i⟩
      exact k.trans (Eq.symm (((t _).mpr b).2 ⟨x,i⟩))
    closed := (Set.ext (D.read h)).symm ▸ D.rule.closed }
  check f e := ((D.read h f).mp e).2

theorem result (f : Perm α) :
    f ∈ (D.install v q).data.read.accepts ↔ f ∈ D.need.accepts ∧ Rows H K D.ink f :=
  D.read q f

end Problem

end QIso.Sweep

