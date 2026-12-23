import Quasigroup.BatchWalkIterate
import Quasigroup.BatchWalkLabel

/-! The result is exact for a specified parameter and any total function used to describe its action on the generated row. The extension need only be bijective on that row. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchWalk
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard NameLift Sweep
universe u v w t
variable {G : Type u} [Group G] {X Y Z D α β : Type u} {n c : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 3700000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
open Grow
variable [Fintype α] [Fintype β] {A : Set α} {B : Set β}
   (P : Table α) (Q : Table β)
   (a : Access G n c ε) (m : Room α n)

namespace Track
variable (T : Track G ↥A ↥B) (b : Nat.card β ≤ n) (u : α → D) (v : β → D)

theorem full_iff (g : G) (f : α → β) :
    (T.full P Q a m b).data.Reads g f ↔ T.Reads g f ∧ RowMap P Q A B f := by
  constructor
  · intro h
    have bij := (T.full P Q a m b).data.bij h
    obtain ⟨t,r⟩ := (T.full_read P Q a m b g f bij.injOn).mp h
    exact ⟨t,bij,r⟩
  rintro ⟨t,h⟩
  exact (T.full_read P Q a m b g f h.bij.injOn).mpr ⟨t,h.prod⟩

def extend : Bill (Track G ↥(P.gen A) ↥(Q.gen B)) (n+2) n c ε :=
  (T.full P Q a m b).attach fun U =>
    U.check a (m.labels ε _) (u ∘ Subtype.val) (v ∘ Subtype.val)

theorem extend_out : Compact n (T.extend P Q a m b u v).data.out :=
  check_out a (T.full P Q a m b).data (m.labels ε _) (u ∘ Subtype.val) (v ∘ Subtype.val)

theorem extend_iff (g : G) (f : α → β) :
    (T.extend P Q a m b u v).data.Reads g f ↔
      (T.Reads g f ∧ RowMap P Q A B f) ∧ Set.EqOn u (v ∘ f) (P.gen A) := by
  rw [←T.full_iff P Q a m b g f]
  let W := (T.full P Q a m b).data
  refine (W.check_iff a (m.labels ε _) (u ∘ Subtype.val) (v ∘ Subtype.val)
    g Subtype.val Subtype.val f).trans ?_
  constructor
  · rintro ⟨t,r,l⟩
    exact ⟨⟨t,r⟩,fun x h => (l ⟨x,h⟩).trans (congrArg v (r ⟨x,h⟩))⟩
  rintro ⟨⟨t,r⟩,l⟩
  exact ⟨t,r,fun x => (l x.property).trans (congrArg v (r x).symm)⟩

end Track
end QIso.BatchWalk

