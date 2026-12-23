import Quasigroup.SweepLoad

/-! Materialize each layer on its actual points by sending the current representative and every generator once. Reading the next layer need not unfold previous multiplication words. -/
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
namespace Run
variable (D : Run (Perm α) A B)

omit [Fintype α] in
theorem same {g : Perm α} (u : D.Reads f) (v : ∀ x ∈ A, f x = g x) : D.Reads g := by
  obtain ⟨a,h,t⟩ := u
  exact ⟨a,h,fun x => (t x).trans (v x.val x.property)⟩

variable (M : Run (Perm α) (S : Set α) (T : Set α))

def store : Run (Perm α) (S : Set α) (T : Set α) :=
  load (M.map.write (S := S) (T := T)) fun g h => M.onto ((M.map.write_iff g).mp h).1

theorem stored (f : Perm α) : M.store.Reads f ↔ M.Reads f := by
  rw [store,load_iff]
  constructor
  · rintro ⟨g,h,t⟩
    exact M.same ((M.map.write_iff g).mp h).1 t
  intro h
  have e : Covers S T f := by
    intro x
    change x ∈ (S : Set α) ↔ f x ∈ (T : Set α)
    rw [← M.onto h]
    exact f.injective.mem_set_image.symm
  refine ⟨pad e,(M.map.write_iff _).mpr ⟨M.same h ?_,?_⟩,?_⟩
  · exact fun _ i => (pad_in e i).symm
  · exact fun _ i => pad_out e i
  exact fun _ i => pad_in e i

def reset : Run (Perm α) A B :=
  ((D.changeSets A.coe_toFinset.symm B.coe_toFinset.symm).store).changeSets
    A.coe_toFinset B.coe_toFinset

theorem reset_iff (f : Perm α) : D.reset.Reads f ↔ D.Reads f := by
  rw [reset,reads_change,stored,reads_change]

end Run

end QIso.Sweep

