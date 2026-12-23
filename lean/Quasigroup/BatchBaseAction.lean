import Quasigroup.BatchBaseModel

/-! Sift on the disjoint union of the root points and the vectors. Neither restriction is required to be faithful on its own. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchBase
open Equiv Short Schreier Glue Geometry Outline Carry Clifford
universe u v w t
variable {α β δ : Type u} [Fintype α] [Fintype β] [Fintype δ]
    {P : Table α} {Q : Table β} {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
    {n c k l : ℕ} {R : List Axis.{u}} {ε : ℝ}
set_option maxHeartbeats 5300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 380000
open Follow
variable {v : Axis.{u}} {W : Type u} [Add W]
    {A : Profile P v.V} {B : Profile Q W} (a : Place A H H') (b : Place B K K')
    (o : Sheet H K) (p : Plan A B (a.gate b o))
variable (w : NameBoard.Ready n c ε) (law : KnownBoard.Laws.{u} c)
    (ambient : Fintype.card δ ≤ n) (room : Carry.volume (v::R) ≤ 2 * Real.logb 2 n)
    (t : PointCode.Record o R (Follow.price n (PrimeCuts.tableZ n ε)))

abbrev Domain (A : Profile P v.V) := A.Root ⊕ v.V

def action : MulAction p.GroupOf (Domain A) where
  smul g := Sum.map ((p.linear g).1 : A.Root → A.Root) ((p.linear g).2 : v.V → v.V)
  one_smul := by
    intro x
    change Sum.map ((p.linear 1).1 : A.Root → A.Root) ((p.linear 1).2 : v.V → v.V) x = x
    rw [map_one]
    cases x <;> rfl
  mul_smul := by
    intro g h x
    cases x <;> rfl

def points (X : Type u) [Finite X] : List X :=
  letI := Fintype.ofFinite X
  Finset.univ.toList

theorem full (X : Type u) [Finite X] (x : X) : x ∈ points X := by
  letI := Fintype.ofFinite X
  simp [points]

theorem length (X : Type u) [Finite X] : (points X).length = Nat.card X := by
  letI := Fintype.ofFinite X
  simp [points,Nat.card_eq_fintype_card]

omit [Fintype δ] in
theorem based :
    letI := action a b o p
    Sims.Base (⊤ : Subgroup p.GroupOf) (points (Domain A)) := by
  letI := action a b o p
  intro g _ h
  apply p.faithful
  rw [map_one]
  exact Prod.ext (Equiv.ext fun x => Sum.inl.inj (h (Sum.inl x) (full _ _)))
    (AddEquiv.ext fun x => Sum.inr.inj (h (Sum.inr x) (full _ _)))

end QIso.BatchBase

