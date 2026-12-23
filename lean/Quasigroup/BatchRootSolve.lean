import Quasigroup.BatchRootAttempt
import Quasigroup.BatchRootRelation

/-! Merge branches in the base group. Coset closure is justified by the tagged row relation, not by the shape of a tuple of root guesses. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchRoot
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
variable [Fintype α] (U : Family.Base V G) (M N : Side α D)
    (i j : V.Names) (a : BatchWalk.Access G n c ε) (m : BatchWalk.Room α n)
variable (w : Display U) (r : G) (S : List G)

def choices : List (Choice V M i) := Finset.univ.toList

def tries := (choices M i).map (attempt U M N i j a m (some (r,S)) w)

def answers := (tries U M N i j a m w r S).map Attempt.state

def solve := Records.join (answers U M N i j a m w r S)

theorem by_tuple (g : G) :
    (g ∈ coset r (groupOf S) ∧ Allows U M N i j g) ↔
      ∃ t ∈ tries U M N i j a m w r S, Has t.state g := by
  constructor
  · rintro ⟨u,e,h⟩
    exact ⟨_,List.mem_map.mpr ⟨values i M e,by simp [choices],rfl⟩,
      hit U M N i j a m _ w h u⟩
  rintro ⟨t,_,p⟩
  have good := t.sound g p
  exact ⟨good.1,_,good.2⟩

theorem correct :
    (reply (solve U M N i j a m w r S)).Correct
      (fun g => g ∈ coset r (groupOf S) ∧ Allows U M N i j g) := by
  let F := goal U M N i j r S
  have union : (reply (solve U M N i j a m w r S)).Correct F.accepts := by
    apply Records.union_correct
    intro g
    refine (goal_iff U M N i j r S g).trans ((by_tuple U M N i j a m w r S g).trans ?_)
    constructor
    · rintro ⟨t,p,h⟩
      exact ⟨_,List.mem_map.mpr ⟨t,p,rfl⟩,h⟩
    rintro ⟨_,e,h⟩
    obtain ⟨t,p,rfl⟩ := List.mem_map.mp e
    exact ⟨t,p,h⟩
  exact fun g => (goal_iff U M N i j r S g).symm.trans (union g)

theorem relation_correct {T : Type u} (L : T → Side α D) :
    (relation U L).Correct (fun r S x y => solve U (L x.1) (L y.1) x.2 y.2 a m w r S) :=
  fun _ _ _ _ => correct _ _ _ _ _ _ _ _ _ _
end QIso.BatchRoot

