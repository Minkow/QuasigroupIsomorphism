import Quasigroup.SweepProblem

/-! An initial guess is a single bijection of singleton sets with the trivial acting group. Multiplication and the last equality pass construct its entire partial record. -/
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

open Agenda
variable (P Q : Table α) (x y : α)

def unitMap (x y : α) : ↥({x} : Set α) ≃ ↥({y} : Set α) where
  toFun _ := ⟨y,rfl⟩
  invFun _ := ⟨x,rfl⟩
  left_inv z := Subtype.ext (Set.mem_singleton_iff.mp z.property).symm
  right_inv z := Subtype.ext (Set.mem_singleton_iff.mp z.property).symm

def start : Run (Perm α) ({x} : Set α) ({y} : Set α) where
  out := some (1,[])
  map := {
    act _ _ := unitMap x y
    triple := fun _ _ _ _ _ _ _ _ => rfl }

omit [Fintype α] in
theorem start_iff (f : Perm α) : (start x y).Reads f ↔ f x = y := by
  constructor
  · rintro ⟨_,_,h⟩
    exact (h ⟨x,rfl⟩).symm
  intro h
  refine ⟨1,Motion.base _ _,fun z => ?_⟩
  exact (h.symm.trans (congrArg f (Set.mem_singleton_iff.mp z.property).symm))

def firstTask : Problem (first P x) (first Q y) where
  ink := Ink.point x y
  need := Guard.point x y
  inside := by
    intro f g t i
    have v : x ∈ (first P x).S :=
      (initial_set P x).symm.subset (P.seed _ (Set.mem_singleton _))
    exact (t x v).symm.trans i

def bootState := (start x y).complete (initial_set P x).symm (Ink.point x y) (first Q y)

theorem bootState_ok : (firstTask P Q x y).Exact (bootState P Q x y) := by
  intro f
  dsimp only
  rw [Problem.shape]
  exact ((show (start x y).Reads f ↔ f x = y from start_iff x y f).symm.and
    Iff.rfl |>.and Iff.rfl).trans ((start x y).complete_iff
      (initial_set P x).symm (Ink.point x y) (first Q y) f).symm

def boot := (firstTask P Q x y).install _ (bootState_ok P Q x y)

theorem boot_iff (f : Perm α) :
    (boot P Q x y).permits f ↔ P.Iso Q f ∧ f x = y := by
  refine ⟨fun h => ⟨h.1,h.2.1⟩,?_⟩
  rintro ⟨iso,rfl⟩
  exact ⟨iso,rfl,((firstTask P Q x (f x)).result (bootState_ok P Q x (f x)) f).mpr
    ⟨rfl,from_arrow (starts iso x) (a := Ink.point _ _) rfl⟩⟩

end QIso.Sweep

