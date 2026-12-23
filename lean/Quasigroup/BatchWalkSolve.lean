import Quasigroup.BatchWalkExtend

/-! A fixed-root call consists of one guard on the initial positions, n+1 multiplication rounds, and a final color comparison. No test assumes that the additional points are disjoint from the old set. -/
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
variable [Fintype X] [Fintype Y] (T : Track G X Y)
   (p : X → α) (q : Y → β) (cap : Nat.card (X × X) ≤ limit n ε)
   (b : Nat.card β ≤ n) (u : α → D) (v : β → D)

namespace Track

def solve : Bill (Track G ↥(P.gen (Set.range p)) ↥(Q.gen (Set.range q))) (n+3) n c ε :=
  let t := T.cut a p q cap
  let r := t.data.extend P Q a m b u v
  ⟨r.data,r.spent+t.spent,by
    rw [Nat.cast_add,show n+3 = (n+2)+1 from rfl,Nat.cast_add,add_mul]
    exact add_le_add r.le t.le⟩

theorem compact : Compact n (T.solve P Q a m p q cap b u v).data.out :=
  extend_out P Q a m (T.cut a p q cap).data b u v

def Good (T : Track G X Y) (g : G) (f : α → β) :=
  T.Binds g p q f ∧ RowMap P Q (Set.range p) (Set.range q) f ∧
    Set.EqOn u (v ∘ f) (P.gen (Set.range p))

theorem solve_iff (g : G) (f : α → β) :
    (T.solve P Q a m p q cap b u v).data.Reads g f ↔ Good P Q p q u v T g f := by
  refine (extend_iff P Q a m (T.cut a p q cap).data b u v g f).trans ?_
  rw [cut_read]
  exact ⟨fun ⟨⟨⟨r,_⟩,k⟩,l⟩ => ⟨r,k,l⟩,
    fun ⟨r,k,l⟩ => ⟨⟨⟨r,k.bij.injOn.mono (P.seed _)⟩,k⟩,l⟩⟩

theorem result (default : α → β) (g : G) :
    Has (T.solve P Q a m p q cap b u v).data.out g ↔ ∃ f, Good P Q p q u v T g f := by
  let R := (T.solve P Q a m p q cap b u v).data
  exact ⟨fun h => ⟨R.extent default g h,
    (T.solve_iff P Q a m p q cap b u v _ _).mp (R.reads _ g h)⟩,
    fun ⟨_,t⟩ => ((T.solve_iff P Q a m p q cap b u v _ _).mpr t).choose⟩

end Track
end QIso.BatchWalk

