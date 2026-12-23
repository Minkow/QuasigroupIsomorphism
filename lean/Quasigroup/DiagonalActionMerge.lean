import Quasigroup.DiagonalActionRestore

/-! Take the union inside the original group. The result is one coset even if the action on positions is not faithful. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.DiagonalAction
open Matrix Carry Wiring Wiring.Copies Finset
universe u v w t z
variable (B : Axis.{u}) {I : Type v} (A : I → Axis.{u}) {X : Type w}
  {d T W a n m : ℕ} {η ζ : ℝ}
variable [Fintype I]
open Numbering.Paper
open Glue Schreier
variable {Z : Type z} [MulAction (Changes A) X] (c e : X → Z)

def branches (n : ℕ) (U : Delta A → Program A a) :=
  (classes A).toList.map (restore A n U)

def solve (n : ℕ) (U : Delta A → Program A a) :=
  Soluble.shrink (member A) (Records.join (branches A n U))

theorem branch_count (size : Bound A W d n η) (U : Delta A → Program A a) :
    (branches A n U).length ≤ 2^(W*Fintype.card I) := by
  rw [branches,List.length_map,length_toList]
  exact class_count A size

theorem compressed (U : Delta A → Program A a) (size : Nat.card (Tuple A) ≤ 2^d)
    {g : Changes A} {L : List (Changes A)} (e : solve A n U = some (g,L)) :
    L.length ≤ d^2 := Wiring.short A _ size e

variable [Finite X] {b : ℝ} (h : Space A (Nat.card X) a b)
  {k : ℕ} {U : Delta A → Program A a} (p : Plan A c e T d n a k U)
include h p

theorem whole (g : Changes A) :
    ScalarOrbit.Matches c e g ↔ ∃ s ∈ branches A n U, (reply s).denotes g := by
  constructor
  · intro m
    exact ⟨_,List.mem_map.mpr ⟨determinant A g,mem_toList.mpr (mem_univ _),rfl⟩,
      (restored A c e h p _ _).mpr ⟨m,rfl⟩⟩
  rintro ⟨s,l,m⟩
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp l
  exact ((restored A c e h p r _).mp m).1

theorem solve_ok : (reply (solve A n U)).Correct (ScalarOrbit.Matches c e) := by
  intro g
  rw [solve,Soluble.shrink_eq (member_iff A)]
  exact Records.union_correct (ScalarOrbit.goal (Changes A) c e) _ (whole A c e h p) g

end QIso.DiagonalAction

