import Quasigroup.FollowSheet

/-! The moving part of a stored subgroup acts faithfully on the actual known table. All points outside it are fixed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
variable {H' : Stage P} {K' : Stage Q} {f g : Perm α}
namespace Sheet
variable (b : Sheet H K)

open Short
variable {r : Perm α} {L : List (Perm α)}
  (h : b.data.out = some (r,L))

include h
omit [Fintype α]

theorem raw (u : groupOf L) : Raw b.data.out (r*u.val) := by
  rw [h]
  exact ⟨(r,L),List.mem_singleton_self _,mem_coset.mpr ⟨u.val,u.property,rfl⟩⟩

theorem recordRows (u : groupOf L) : Rows H K b.ink (r*u.val) :=
  b.check _ ⟨_,b.raw h u,fun _ _ => rfl⟩

theorem baseRows : Rows H K b.ink r := by simpa using b.recordRows h 1

theorem motion (u : groupOf L) (x : α) : u.val x ∈ H.S ↔ x ∈ H.S :=
  ((b.baseRows h).carries _).trans ((b.recordRows h u).carries _).symm

theorem unmoved (u : groupOf L) (x : α) (i : x ∉ H.S) : u.val x = x := by
  apply r.injective
  have t : Raw b.data.out r := by simpa using b.raw h 1
  exact b.data.tight (b.raw h u) t x i

theorem auto (u : groupOf L) (x : α) (i : x ∈ H.S) (y : α) (j : y ∈ H.S) :
    u.val (P.mul x y) = P.mul (u.val x) (u.val y) := by
  apply r.injective
  exact ((b.recordRows h u).product x i y j).trans
    ((b.baseRows h).product _ ((b.motion h u _).mpr i) _ ((b.motion h u _).mpr j)).symm

end Sheet

end QIso.Follow

